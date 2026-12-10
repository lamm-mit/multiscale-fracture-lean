#!/usr/bin/env python3
"""Fast (numba) MD of the 1D fracture chain, same model as sim/md1d.py.

Chain of N = NF + NB atoms (mass m), nearest-neighbour bonds: force k d for stretch d <= d_on,
k d_on + k1 (d - d_on) beyond (k1 = k: harmonic).  Atoms >= NF are glued to a rigid
substrate by springs kp that snap for good at |u| = r_break.  Free part pre-strained to eps0,
left end gripped.  Equilibrated with drag (glue cannot snap), then released from rest.
Optional drag eta on atoms and bond viscosity nu during the run.

Units and defaults are those of the 2004 Buehler-Gao preprint (m = 1, k = 28.5732,
a0 = 2^(1/6), r_break = 0.008, kp = 0.003 k).  Speeds are in atoms per unit time; the
small-strain sound speed is c0 = sqrt(k/m).
"""
import numpy as np
from numba import njit

A0 = 2.0 ** (1.0 / 6.0)
K = 28.5732
RB = 0.008


@njit(cache=True)
def _acc(u, v, pinned, k, k1, d_on, kp, drag, nu, m, a):
    N = u.shape[0]
    for i in range(N):
        a[i] = 0.0
    for i in range(N - 1):
        d = u[i + 1] - u[i]
        if d <= d_on:
            f = k * d
        else:
            f = k * d_on + k1 * (d - d_on)
        if nu != 0.0:
            f += nu * (v[i + 1] - v[i])
        a[i] += f
        a[i + 1] -= f
    for i in range(N):
        if pinned[i]:
            a[i] -= kp * u[i]
        a[i] -= drag * v[i]
        a[i] /= m
    a[0] = 0.0
    a[N - 1] = 0.0


@njit(cache=True)
def _run(u, v, pinned, k, k1, d_on, kp, m, rb, dt, nsteps, drag, nu, can_snap,
         snap_every, snap_t, snap_i, snaps_u, snaps_v, rec_lo, rec_hi):
    N = u.shape[0]
    a = np.zeros(N)
    vh = np.zeros(N)
    _acc(u, v, pinned, k, k1, d_on, kp, drag, nu, m, a)
    ns = 0
    t = 0.0
    isnap = 0
    for it in range(nsteps):
        for i in range(N):
            vh[i] = v[i] + 0.5 * dt * a[i]
            u[i] += dt * vh[i]
        _acc(u, vh, pinned, k, k1, d_on, kp, drag, nu, m, a)
        for i in range(N):
            v[i] = vh[i] + 0.5 * dt * a[i]
        v[0] = 0.0
        v[N - 1] = 0.0
        t += dt
        if can_snap:
            changed = False
            for i in range(N):
                if pinned[i] and abs(u[i]) >= rb[i]:
                    pinned[i] = False
                    if ns < snap_t.shape[0]:
                        snap_t[ns] = t
                        snap_i[ns] = i
                    ns += 1
                    changed = True
            if changed:
                _acc(u, v, pinned, k, k1, d_on, kp, drag, nu, m, a)
        if snap_every > 0 and (it + 1) % snap_every == 0 and isnap < snaps_u.shape[0]:
            for j in range(rec_hi - rec_lo):
                snaps_u[isnap, j] = u[rec_lo + j]
                snaps_v[isnap, j] = v[rec_lo + j]
            isnap += 1
    return ns, isnap


def simulate(k=K, k1=None, eps_on=None, kp=None, m=1.0, r_break=RB, eps0=6.236e-4,
             NF=2000, NB=3000, dt=0.005, eta=0.0, nu=0.0, eta_eq=0.3, t_eq=150.0,
             T=None, frac=0.85, snap_dt=None, rec=None):
    """Returns dict with snapping history and optional snapshots.

    snap_dt: time between recorded frames (None: no frames).  rec = (lo, hi) atom range."""
    k1 = k if k1 is None else k1
    kp = 0.003 * k if kp is None else kp
    d_on = 1e30 if eps_on is None else eps_on * A0
    N = NF + NB
    u = np.zeros(N)
    u[:NF] = -eps0 * A0 * (NF - np.arange(NF))
    v = np.zeros(N)
    pinned = np.zeros(N, np.bool_)
    pinned[NF:] = True
    dummy_t = np.zeros(1); dummy_i = np.zeros(1, np.int64)
    dummy = np.zeros((1, 1))
    rb = np.full(N, float(r_break)) if np.isscalar(r_break) else np.asarray(r_break, float)
    _run(u, v, pinned, k, k1, d_on, kp, m, rb, dt, int(t_eq / dt), eta_eq, 0.0, False,
         0, dummy_t, dummy_i, dummy, dummy, 0, 1)
    v[:] = 0.0
    u_init = u.copy()
    c0 = np.sqrt(k / m)
    cmax = np.sqrt(max(k, k1) / m)
    if T is None:
        T = frac * NF / cmax
    nsteps = int(T / dt)
    snap_t = np.zeros(N); snap_i = np.zeros(N, np.int64)
    if rec is None:
        rec = (0, N)
    if snap_dt:
        every = max(1, int(round(snap_dt / dt)))
        nf = nsteps // every
        su = np.zeros((nf, rec[1] - rec[0])); sv = np.zeros_like(su)
    else:
        every = 0; su = dummy; sv = dummy
    ns, nfr = _run(u, v, pinned, k, k1, d_on, kp, m, rb, dt, nsteps, eta, nu, True,
                   every, snap_t, snap_i, su, sv, rec[0], rec[1])
    snaps = np.column_stack([snap_t[:ns], snap_i[:ns] - NF])
    out = dict(k=k, k1=k1, kp=kp, m=m, d_on=d_on, eps_on=eps_on, r_break=r_break, NF=NF, NB=NB,
               c0=c0, eps0=(u_init[NF // 2 + 1] - u_init[NF // 2]) / A0, snaps=snaps, u=u, v=v,
               u_init=u_init, pinned=pinned, T=T, tip=int(np.argmax(pinned)), dt=dt)
    if snap_dt:
        out.update(frames_u=su[:nfr], frames_v=sv[:nfr], frame_dt=every * dt, rec=rec)
    if ns >= 40:
        seg = snaps[(2 * ns) // 3:]       # last third: the approach to steady speed is slow near c0
        w = np.polyfit(seg[:, 0], seg[:, 1], 1)[0]
        out.update(speed=w, alpha=w / c0)
        tip = out['tip']
        lo, hi = tip - 400, tip - 100
        if lo > NF:
            st = (u[lo + 1:hi + 1] - u[lo:hi]) / A0
            out.update(eps_e=st.mean(), eps_e_amp=(st.max() - st.min()) / 2)
    return out


# ---------------------------------------------------------------- theory
def continuum_speed(G0, Gam):
    """Harmonic continuum with R = Gamma: v/c0 = (G0 - Gam)/(G0 + Gam)."""
    G0 = np.asarray(G0, float)
    return np.where(G0 > Gam, (G0 - Gam) / (G0 + Gam), np.nan)


def _bisect(f, lo, hi, n=200):
    flo = f(lo)
    for _ in range(n):
        mid = 0.5 * (lo + hi)
        fm = f(mid)
        if np.sign(fm) == np.sign(flo):
            lo, flo = mid, fm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def lattice_R_over_Gamma(alpha, kp_over_k):
    """Exact lattice resistance R/Gamma = (zeta1/xi1)^2 (WienerHopf/Roots), valid for
    1/2 <= alpha < 1 (one real root each).  alpha = w/c0.  Free chain:
    alpha^2 x^2 = 2(1 - cos x); bonded chain: alpha^2 z^2 = 2(1 - cos z) + kp/k."""
    a2 = alpha ** 2
    fx = lambda x: a2 * x * x - 2 * (1 - np.cos(x))
    fz = lambda z: a2 * z * z - 2 * (1 - np.cos(z)) - kp_over_k
    # positive roots in (0, 2pi/alpha-ish): free chain root lies in (0, 2pi)
    xs = np.linspace(1e-6, 2 * np.pi, 20001)
    def last_root(f):
        fv = f(xs)
        idx = np.where(np.sign(fv[1:]) != np.sign(fv[:-1]))[0]
        idx = idx[xs[idx] > 1e-3]
        i = idx[-1] if len(idx) else None
        return None if i is None else _bisect(f, xs[i], xs[i + 1])
    x1 = last_root(fx); z1 = last_root(fz)
    if x1 is None or z1 is None:
        return np.nan
    return (z1 / x1) ** 2


def lattice_speed(G0, Gam, kp_over_k):
    """Solve G0 (1-a)/(1+a) = R(a) on 1/2 <= a < 1 (nan when below 1/2)."""
    g = lambda a: G0 * (1 - a) / (1 + a) - Gam * lattice_R_over_Gamma(a, kp_over_k)
    lo, hi = 0.5, 1 - 1e-7
    if g(lo) < 0:
        return np.nan
    return _bisect(g, lo, hi, 80)


def speed_limit(kp_over_k, r=RB, eps_on=8e-4):
    """Speed limit of a crack whose bonds stay below d_on: c0 sqrt(1 - kp r^2/(k d_on^2))."""
    return np.sqrt(max(0.0, 1 - kp_over_k * r ** 2 / (eps_on * A0) ** 2))
