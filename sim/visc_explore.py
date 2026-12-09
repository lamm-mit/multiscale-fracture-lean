#!/usr/bin/env python3
"""Softening bilinear chain with a small bond viscosity nu (force = sigma(d) + nu d'):
does the steady crack past d_on have a flat wake, and where do bonds cross d_on?"""
import sys
import numpy as np

def run(k=28.5732, k1f=0.25, eps_on=8e-4, kp_over_k=0.003, m=1.0, r_break=0.008, eps0=2.4e-3,
        NF=2000, NB=3000, dt=0.005, nu=0.0, frac=0.85):
    a0 = 2.0 ** (1.0 / 6.0); k1 = k1f * k; kp = kp_over_k * k; d_on = eps_on * a0
    N = NF + NB
    pinned = np.zeros(N, bool); pinned[NF:] = True
    def bf(d): return np.where(d <= d_on, k * d, k * d_on + k1 * (d - d_on))
    def acc(u, v, drag, nu_):
        f = bf(u[1:] - u[:-1]) + nu_ * (v[1:] - v[:-1])
        a = np.zeros(N); a[:-1] += f; a[1:] -= f
        a -= kp * u * pinned; a -= drag * v; a[0] = 0.0; a[-1] = 0.0
        return a / m
    u = np.zeros(N); u[:NF] = -eps0 * a0 * (NF - np.arange(NF)); v = np.zeros(N)
    a = acc(u, v, 0.3, 0.0)
    for _ in range(int(150.0 / dt)):
        vh = v + 0.5 * dt * a; u = u + dt * vh; a = acc(u, vh, 0.3, 0.0); v = vh + 0.5 * dt * a
        v[0] = v[-1] = 0.0
    v[:] = 0.0
    c0 = np.sqrt(k / m); T = frac * NF / c0
    snaps = []; tip = NF
    a = acc(u, v, 0.0, nu)
    for it in range(int(T / dt)):
        vh = v + 0.5 * dt * a; u = u + dt * vh; a = acc(u, vh, 0.0, nu); v = vh + 0.5 * dt * a
        v[0] = v[-1] = 0.0
        s = pinned & (np.abs(u) >= r_break)
        if s.any():
            for i in np.where(s)[0]: snaps.append((it * dt, i - NF))
            pinned[s] = False; a = acc(u, v, 0.0, nu); tip = int(np.argmax(pinned))
    snaps = np.array(snaps)
    if len(snaps) < 400: return None
    seg = snaps[len(snaps) // 2:]
    w = np.polyfit(seg[:, 0], seg[:, 1], 1)[0]
    d = (u[1:] - u[:-1]) / a0
    prof = d[tip - 300: tip + 20] / eps_on           # stretch profile near the tip, in units of d_on
    near = d[tip - 60: tip - 10] / eps_on; far = d[tip - 300: tip - 200] / eps_on
    cross = np.where(np.diff(np.sign(prof - 1.0)) != 0)[0]
    return dict(alpha=w / c0, near_mean=near.mean(), near_amp=(near.max() - near.min()) / 2,
                far_mean=far.mean(), far_amp=(far.max() - far.min()) / 2, ncross=len(cross),
                cross=(cross - 300).tolist()[-6:], pmax=prof.max())

if __name__ == "__main__":
    for k1f, eon in ((0.25, 8e-4), (0.6, 5e-4)):
        vs = np.sqrt(max(0.0, 1 - 0.003 * (0.008 / 2 ** (1 / 6)) ** 2 / eon ** 2))
        print(f"k1/k {k1f} eps_on {eon} c1/c0 {np.sqrt(k1f):.3f} limit {vs:.4f}")
        for e0 in (1.6e-3, 2.4e-3, 4e-3):
            for nu in (0.0, 0.05, 0.3, 1.0):
                o = run(k1f=k1f, eps_on=eon, eps0=e0, nu=nu)
                if o is None: print(f"  eps0 {e0:.1e} nu {nu}: no propagation"); continue
                print(f"  eps0 {e0:.1e} nu {nu:<4}: v/c0 {o['alpha']:.4f} wake(10-60 behind) {o['near_mean']:.3f}±{o['near_amp']:.3f} "
                      f"wake(200-300) {o['far_mean']:.3f}±{o['far_amp']:.3f} max {o['pmax']:.3f} crossings of d_on in last 300 bonds: {o['ncross']} at {o['cross']}", flush=True)
