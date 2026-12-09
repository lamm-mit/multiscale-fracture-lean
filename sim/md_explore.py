#!/usr/bin/env python3
"""Experiments with the 1D chain MD (same model as md1d.py) used to find provable limit cases.

run(...) returns per-run diagnostics:
  alpha        crack speed / c0 (second half of snapping times)
  eps_e        strain emitted behind the tip (plateau mean), eps_amp its ripple amplitude
  smax_tip     largest stretch any bond has while within `zone` bonds of the tip (either side)
  smax_wake    largest stretch ever reached by bonds the tip has passed
  umax_ahead   largest |u|/r_break of a glued atom other than the next one to snap
  order_ok     glue snapped strictly in order, one atom at a time
  tip history  (t, index) for the rise from rest
"""
import sys
import numpy as np


def run(k=28.5732, k1=None, eps_on=None, kp_over_k=0.003, m=1.0, r_break=0.008, eps0=6e-4,
        NF=2000, NB=3000, dt=0.005, zone=30, frac=0.85, eta=0.0):
    a0 = 2.0 ** (1.0 / 6.0)
    k1 = k if k1 is None else k1
    kp = kp_over_k * k
    d_on = np.inf if eps_on is None else eps_on * a0
    N = NF + NB
    pinned = np.zeros(N, bool); pinned[NF:] = True

    def bf(d):
        if not np.isfinite(d_on):
            return k * d
        return np.where(d <= d_on, k * d, k * d_on + k1 * (d - d_on))

    def acc(u, v, drag):
        f = bf(u[1:] - u[:-1])
        a = np.zeros(N)
        a[:-1] += f; a[1:] -= f
        a -= kp * u * pinned
        a -= drag * v
        a[0] = 0.0; a[-1] = 0.0
        return a / m

    u = np.zeros(N); u[:NF] = -eps0 * a0 * (NF - np.arange(NF)); v = np.zeros(N)
    # equilibrate with drag, glue cannot snap
    a = acc(u, v, 0.3)
    for _ in range(int(150.0 / dt)):
        vh = v + 0.5 * dt * a; u = u + dt * vh; a = acc(u, vh, 0.3); v = vh + 0.5 * dt * a
        v[0] = v[-1] = 0.0
    v[:] = 0.0
    eps_free = (u[NF // 2 + 1] - u[NF // 2]) / a0
    c0 = np.sqrt(k / m); cmax = np.sqrt(max(k, k1) / m)
    T = frac * NF / cmax
    snaps = []; tip = NF; order_ok = True
    smax_tip = 0.0; umax_ahead = 0.0
    smax_bond = np.zeros(N - 1)
    a = acc(u, v, eta); t = 0.0
    for it in range(int(T / dt)):
        vh = v + 0.5 * dt * a; u = u + dt * vh; a = acc(u, vh, eta); v = vh + 0.5 * dt * a
        v[0] = v[-1] = 0.0
        t += dt
        s = pinned & (np.abs(u) >= r_break)
        if s.any():
            idx = np.where(s)[0]
            if tip > NF + 200 and (len(idx) > 1 or idx[0] != tip):
                order_ok = False
            for i in idx:
                snaps.append((t, i - NF))
            pinned[s] = False
            a = acc(u, v, eta)
            tip = int(np.argmax(pinned))
        d = u[1:] - u[:-1]
        if tip > NF + 200:                         # steady part only
            smax_tip = max(smax_tip, d[tip - zone: tip + zone].max())
            np.maximum(smax_bond[NF + 100: tip], d[NF + 100: tip], out=smax_bond[NF + 100: tip])
            umax_ahead = max(umax_ahead, np.abs(u[tip + 1: tip + 200]).max() / r_break)
    snaps = np.array(snaps)
    out = dict(eps0=eps_free, kp_over_k=kp_over_k, n=len(snaps), order_ok=order_ok, snaps=snaps,
               smax_tip=smax_tip / a0, umax_ahead=umax_ahead, a0=a0, c0=c0)
    if len(snaps) >= 400:
        seg = snaps[len(snaps) // 2:]
        w = np.polyfit(seg[:, 0], seg[:, 1], 1)[0]
        out['alpha'] = w / c0
        lo, hi = tip - 400, tip - 100
        st = (u[lo + 1:hi + 1] - u[lo:hi]) / a0
        out['eps_e'] = st.mean(); out['eps_amp'] = (st.max() - st.min()) / 2
        out['smax_wake'] = smax_bond[NF + 100: tip - 50].max() / a0
    return out


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "stretch"
    if which == "stretch":
        # A: largest bond stretch against the emitted strain, harmonic chain
        print("kp/k   eps0      v/c0   eps_e     smax_tip/eps_e smax_wake/eps_e  r/a0*sqrt(kp/(k-b))/eps_e  u_ahead/r order")
        for kpk in (0.003, 0.01, 0.03, 0.1, 0.3, 1.0):
            for f in (1.3, 2.0, 4.0):
                e_c = 0.008 / 2 ** (1 / 6) * np.sqrt(kpk)      # continuum threshold strain
                o = run(kp_over_k=kpk, eps0=f * e_c)
                if 'alpha' not in o:
                    print(f"{kpk:<6g} {o['eps0']:.3e} no propagation"); continue
                pred = 0.008 / o['a0'] * np.sqrt(kpk / (1 - o['alpha'] ** 2)) / o['eps_e']
                print(f"{kpk:<6g} {o['eps0']:.3e} {o['alpha']:.4f} {o['eps_e']:.3e} "
                      f"{o['smax_tip'] / o['eps_e']:.4f}         {o['smax_wake'] / o['eps_e']:.4f}"
                      f"           {pred:.4f}                    {o['umax_ahead']:.4f}   {o['order_ok']}",
                      flush=True)

    if which == "softening":
        # B: supersonic softening case: speed against load, compared with the continuum
        # (tip: (k - m v^2) e^2 = kp r^2 / a0^2 with e the strain behind the tip, e < eps_on;
        #  unloading shock from (eps0, at rest) to (e, -v e): v e = s (eps0 - e),
        #  m s^2 = (sigma(eps0) - k e) / (eps0 - e), strains in units of a0)
        def brentq(f, a, b):
            xs = np.linspace(a, b, 4001); fs = np.array([f(x) for x in xs])
            i = np.where(np.sign(fs[1:]) != np.sign(fs[:-1]))[0]
            if not len(i):
                raise ValueError
            lo, hi = xs[i[-1]], xs[i[-1] + 1]          # root with the larger strain
            for _ in range(80):
                mid = 0.5 * (lo + hi)
                if np.sign(f(mid)) == np.sign(f(lo)): lo = mid
                else: hi = mid
            return lo
        k = 28.5732; kpk = 0.003; rr = 0.008 / 2 ** (1 / 6)
        for k1f, eon in ((0.25, 8e-4), (0.25, 5e-4), (0.5, 8e-4)):
            print(f"k1/k = {k1f}, eps_on = {eon}, c1/c0 = {np.sqrt(k1f):.3f}")
            print("eps0       v/c0(MD)  v/c0(cont)  eps_e(MD)  eps_e(cont) smax_tip/eps_on u_ahead/r order")
            for e0 in (1.2e-3, 1.6e-3, 2.4e-3, 4e-3):
                o = run(k1=k1f * k, eps_on=eon, kp_over_k=kpk, eps0=e0, frac=0.85)
                sig = lambda e: e if e <= eon else eon + k1f * (e - eon)     # in units of k
                def res(e):
                    s2 = (sig(o['eps0']) - e) / (o['eps0'] - e)
                    al = np.sqrt(s2) * (o['eps0'] - e) / e
                    return (1 - al ** 2) * e ** 2 - kpk * rr ** 2, al
                try:
                    e_c = brentq(lambda e: res(e)[0], 1e-6, min(eon, o['eps0']) * 0.99999)
                    al_c = res(e_c)[1]
                except Exception as ex:
                    e_c = al_c = float('nan')
                if 'alpha' not in o:
                    print(f"{o['eps0']:.3e} no propagation (cont {al_c:.4f})"); continue
                print(f"{o['eps0']:.3e}  {o['alpha']:.4f}    {al_c:.4f}      {o['eps_e']:.3e}  {e_c:.3e}   "
                      f"{o['smax_tip'] / eon:.3f}           {o['umax_ahead']:.3f}    {o['order_ok']}", flush=True)
    if which == "regimes":
        # B2: does the speed saturate? softening with c1 above / below the saturation speed,
        # and stiffening.  v_sat(cont) = sqrt(1 - kp r^2 / (k d_on^2)).
        kpk = 0.003; rr = 0.008 / 2 ** (1 / 6)
        for k1f, eon in ((0.9, 5e-4), (0.6, 5e-4), (0.3, 5e-4), (1.5, 5e-4), (4.0, 5e-4)):
            vs = np.sqrt(max(0.0, 1 - kpk * rr ** 2 / eon ** 2))
            print(f"k1/k = {k1f}, eps_on = {eon}, c1/c0 = {np.sqrt(k1f):.3f}, v_sat/c0 = {vs:.4f}")
            for e0 in (8e-4, 1.2e-3, 2.4e-3, 4e-3):
                o = run(k1=k1f * 28.5732, eps_on=eon, kp_over_k=kpk, eps0=e0)
                if 'alpha' not in o:
                    print(f"  eps0 {o['eps0']:.3e} no propagation"); continue
                print(f"  eps0 {o['eps0']:.3e}  v/c0 {o['alpha']:.4f}  wake strain {o['eps_e']:.3e}  "
                      f"smax_tip/eps_on {o['smax_tip'] / eon:.3f}  order {o['order_ok']}", flush=True)
    if which == "rise":
        # D: rise from rest, undamped harmonic chain: local speed from the snapping times
        for kpk, f in ((0.003, 1.3), (0.003, 2.0), (0.003, 4.0), (0.1, 2.0), (1.0, 2.0)):
            e_c = 0.008 / 2 ** (1 / 6) * np.sqrt(kpk)
            o = run(kp_over_k=kpk, eps0=f * e_c)
            sn = o['snaps']; c0 = o['c0']
            t, n = sn[:, 0], sn[:, 1]
            loc = []
            for i in range(0, len(sn) - 20, 20):
                loc.append(((n[i] + n[i + 20]) / 2, (n[i + 20] - n[i]) / (t[i + 20] - t[i]) / c0))
            loc = np.array(loc); va = o['alpha']
            dev = np.abs(loc[:, 1] / va - 1)
            def first_within(tol):
                bad = np.where(dev > tol)[0]
                return 0 if not len(bad) else loc[min(bad[-1] + 1, len(loc) - 1), 0]
            print(f"kp/k {kpk}, load {f} x threshold: v/c0 = {va:.4f}; atoms snapped at t=0: "
                  f"{int((t <= 0.0051).sum())}; local speed over bonds 0-20, 20-40, 40-60: "
                  f"{loc[0,1]:.4f} {loc[1,1]:.4f} {loc[2,1]:.4f}; within 5% after bond {first_within(0.05):.0f}, "
                  f"within 1% after bond {first_within(0.01):.0f}; max local speed {loc[:,1].max():.4f}", flush=True)
