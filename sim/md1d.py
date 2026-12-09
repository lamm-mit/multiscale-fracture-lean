#!/usr/bin/env python3
"""Simple molecular dynamics of the one-dimensional fracture model (Buehler & Gao 2004).

A string of atoms (mass m, nearest-neighbour bonds) lies along x.  Atoms with index >= NF are
glued to a rigid substrate by pinning springs (constant kp) that snap for good when the atom
has moved by r_break.  The free part (index < NF) is pre-strained to eps0 and the chain
starts from rest; the debonding front ("crack tip") then runs to the right.

Bonds: force = k*d for stretch d < d_on, and k*d_on + k1*(d - d_on) beyond (biharmonic;
k1 = k gives the harmonic chain; k1 < k softens with strain, which is the supersonic case of
the paper because the small strains near the tip are the stiff ones).

Optional dissipation during the run: --eta (drag on every atom), --nu (viscosity of the bonds).

Defaults follow the 2004 preprint: m = 1, k = 28.5732, a0 = 2^(1/6), r_break = 0.008,
sigma0 = 0.02 (so eps0 = sigma0/(k a0)), damping 0.3 during equilibration.  The preprint does
not list kp for its main runs; kp = 0.003 k is the softest glue of its Table I.

Output: crack speed (fit to the second half of the snapping times) in units of the
small-strain sound speed c0, the strain emitted behind the tip, and, for d_on runs, where
and how often each bond crosses d_on relative to the tip.
"""
import argparse
import numpy as np


def bond_force(d, k, k1, d_on):
    if not np.isfinite(d_on):
        return k * d
    return np.where(d <= d_on, k * d, k * d_on + k1 * (d - d_on))


def simulate(k=28.5732, k1=None, eps_on=None, kp=None, m=1.0, r_break=0.008, sigma0=0.02,
             eps0=None, NF=2000, NB=3000, dt=0.005, eta=0.0, nu=0.0, eta_eq=0.3,
             t_eq=150.0, frac=0.85, verbose=False):
    a0 = 2.0 ** (1.0 / 6.0)
    k1 = k if k1 is None else k1
    kp = 0.003 * k if kp is None else kp
    d_on = np.inf if eps_on is None else eps_on * a0
    E = k * a0
    if eps0 is None:                       # strain of the free part under stress sigma0
        e_lin = sigma0 / E
        eps0 = e_lin if e_lin * a0 <= d_on else (sigma0 - k * d_on) / (k1 * a0) + d_on / a0
    N = NF + NB
    u = np.zeros(N)
    u[:NF] = -eps0 * a0 * (NF - np.arange(NF))
    v = np.zeros(N)
    pinned = np.zeros(N, bool)
    pinned[NF:] = True

    def acc(u, v, pinned, drag):
        d = u[1:] - u[:-1]
        f = bond_force(d, k, k1, d_on)
        if nu:
            f = f + nu * (v[1:] - v[:-1])
        a = np.zeros(N)
        a[:-1] += f
        a[1:] -= f
        a -= kp * u * pinned
        a -= drag * v
        a[0] = 0.0
        a[-1] = 0.0
        return a / m

    def step(u, v, a, pinned, drag):
        vh = v + 0.5 * dt * a
        u = u + dt * vh
        a = acc(u, vh, pinned, drag)
        v = vh + 0.5 * dt * a
        v[0] = 0.0
        v[-1] = 0.0
        return u, v, a

    # equilibration: glue cannot snap, drag eta_eq removes the start-up waves
    a = acc(u, v, pinned, eta_eq)
    for _ in range(int(t_eq / dt)):
        u, v, a = step(u, v, a, pinned, eta_eq)
    v[:] = 0.0
    eps_free = (u[NF // 2 + 1] - u[NF // 2]) / a0

    # fracture run, from rest
    c0 = np.sqrt(k / m)                    # small-strain sound speed, in atoms per unit time
    cmax = np.sqrt(max(k, k1) / m)
    T = frac * NF / cmax                   # stop before the wave reflected at the grip returns
    snaps = []                             # (time, atom index relative to NF)
    above = (u[1:] - u[:-1]) > d_on
    ncross = np.zeros(N - 1, int)
    cross_rel = []                         # bond index minus tip index at each crossing
    tip = NF
    a = acc(u, v, pinned, eta)
    t = 0.0
    for it in range(int(T / dt)):
        u, v, a = step(u, v, a, pinned, eta)
        t += dt
        s = pinned & (np.abs(u) >= r_break)
        if s.any():
            for i in np.where(s)[0]:
                snaps.append((t, i - NF))
            pinned[s] = False
            a = acc(u, v, pinned, eta)
            tip = int(np.argmax(pinned))
        if np.isfinite(d_on):
            now = (u[1:] - u[:-1]) > d_on
            ch = np.where(now != above)[0]
            ch = ch[(ch > 10) & (ch < N - 10)]
            if ch.size:
                ncross[ch] += 1
                cross_rel.extend((ch - tip).tolist())
            above = now
    snaps = np.array(snaps)
    out = dict(eps0=eps_free, c0=c0, kp_over_k=kp / k, n_snapped=len(snaps), snaps=snaps,
               u=u, v=v, tip=tip, NF=NF, a0=a0, d_on=d_on)
    if len(snaps) >= 40:
        seg = snaps[len(snaps) // 2:]
        w = np.polyfit(seg[:, 0], seg[:, 1], 1)[0]
        q = snaps[len(snaps) // 4: len(snaps) // 2]
        w_early = np.polyfit(q[:, 0], q[:, 1], 1)[0]
        out.update(speed=w, alpha=w / c0, alpha_early=w_early / c0)
        lo, hi = tip - 400, tip - 100      # emitted strain: plateau behind the tip
        if lo > NF:
            st = (u[lo + 1:hi + 1] - u[lo:hi]) / a0
            out.update(eps_emitted=st.mean(), eps_emitted_minmax=(st.min(), st.max()))
    if np.isfinite(d_on) and cross_rel:
        cr = np.array(cross_rel)
        passed = ncross[NF + 20: tip - 20] if tip - 20 > NF + 20 else np.array([], int)
        free = ncross[NF - 300: NF - 20]
        out.update(crossings_free_part=(int(free.min()), int(np.median(free)), int(free.max())))
        out.update(cross_rel_minmax=(int(cr.min()), int(cr.max())),
                   cross_rel_median=float(np.median(cr)),
                   crossings_per_bond=(int(passed.min()), int(np.median(passed)),
                                       int(passed.max())) if passed.size else None)
    return out


def report(o, label=""):
    print(f"--- {label}")
    print(f"  kp/k = {o['kp_over_k']:.4g}, pre-strain eps0 = {o['eps0']:.5g}, "
          f"snapped bonds = {o['n_snapped']}")
    if 'alpha' not in o:
        print("  no sustained propagation")
        return
    print(f"  crack speed v/c0 = {o['alpha']:.4f} (second half), {o['alpha_early']:.4f} "
          f"(second quarter)")
    if 'eps_emitted' in o:
        lo, hi = o['eps_emitted_minmax']
        print(f"  strain behind the tip: mean {o['eps_emitted']:.5g} "
              f"(min {lo:.5g}, max {hi:.5g}); ratio to eps0 = {o['eps_emitted'] / o['eps0']:.4f}")
    if 'cross_rel_minmax' in o:
        print(f"  bonds cross d_on at (bond - tip) between {o['cross_rel_minmax'][0]} and "
              f"{o['cross_rel_minmax'][1]}, median {o['cross_rel_median']:.0f} "
              f"(negative = behind the tip)")
        print(f"  crossings per bond the tip has passed (min, median, max): "
              f"{o['crossings_per_bond']}")
        print(f"  crossings per bond of the initially free part near the start (min, median, "
              f"max): {o['crossings_free_part']}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--k", type=float, default=28.5732)
    p.add_argument("--k1", type=float, default=None, help="large-stretch spring constant")
    p.add_argument("--eps-on", type=float, default=None, help="onset strain (r_on - a0)/a0")
    p.add_argument("--kp", type=float, default=None, help="pinning constant (default 0.003 k)")
    p.add_argument("--r-break", type=float, default=0.008)
    p.add_argument("--sigma0", type=float, default=0.02)
    p.add_argument("--eps0", type=float, default=None, help="pre-strain (overrides sigma0)")
    p.add_argument("--NF", type=int, default=2000)
    p.add_argument("--NB", type=int, default=3000)
    p.add_argument("--dt", type=float, default=0.005)
    p.add_argument("--eta", type=float, default=0.0, help="drag on atoms during the run")
    p.add_argument("--nu", type=float, default=0.0, help="bond viscosity during the run")
    a = p.parse_args()
    o = simulate(k=a.k, k1=a.k1, eps_on=a.eps_on, kp=a.kp, r_break=a.r_break, sigma0=a.sigma0,
                 eps0=a.eps0, NF=a.NF, NB=a.NB, dt=a.dt, eta=a.eta, nu=a.nu)
    report(o, "run")
