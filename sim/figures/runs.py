#!/usr/bin/env python3
"""Run the MD sweeps used by the figures; results go to sim/figures/data/*.npz.

  python3 runs.py harmonic | softening | rise | profiles | xt | viscous | all
"""
import os
import sys
import numpy as np
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mdcore import simulate, A0, K, RB  # noqa: E402

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
os.makedirs(DATA, exist_ok=True)


def eps_for(G_over_Gam, kpk):
    """pre-strain giving G0/Gamma (harmonic far field): k d^2/2 = ratio * kp r^2/2."""
    return np.sqrt(G_over_Gam * kpk) * RB / A0


def _harm(args):
    kpk, g = args
    o = simulate(kp=kpk * K, eps0=eps_for(g, kpk), NF=8000, NB=12000)
    return kpk, g, o['eps0'], o.get('alpha', np.nan), o.get('eps_e', np.nan), o['snaps'].shape[0]


def harmonic():
    kps = (0.003, 0.03, 0.3)
    gs = (1.05, 1.2, 1.4, 1.7, 2.0, 2.55, 3.0, 4.0, 5.0, 7.0, 10.0, 14.0, 20.0, 30.0, 50.0)
    with Pool(4) as p:
        res = p.map(_harm, [(a, b) for a in kps for b in gs])
    np.save(os.path.join(DATA, "harmonic_sweep.npy"), np.array(res))
    for r in res:
        print("kp/k %.3g G0/Gam %5.2f eps0 %.3e v/c0 %.4f eps_e %.3e n %d" % r, flush=True)


def _soft(args):
    k1f, eon, e0 = args
    o = simulate(k1=k1f * K, eps_on=eon, eps0=e0, NF=8000, NB=12000)
    return k1f, eon, o['eps0'], o.get('alpha', np.nan), o.get('eps_e', np.nan)


def softening():
    jobs = []
    for k1f in (0.25, 0.5, 0.9, 2.0):
        for e0 in (8.5e-4, 1.0e-3, 1.2e-3, 1.4e-3, 1.7e-3, 2.0e-3, 2.4e-3, 3.0e-3, 4.0e-3, 5.5e-3,
                   7.5e-3, 1.0e-2):
            jobs.append((k1f, 8e-4, e0))
    with Pool(4) as p:
        res = p.map(_soft, jobs)
    np.save(os.path.join(DATA, "softening_sweep.npy"), np.array(res))
    for r in res:
        print("k1/k %.2f eps_on %.1e eps0 %.3e v/c0 %.4f eps_e %.3e" % r, flush=True)


def _rise(args):
    kpk, g, eta = args
    o = simulate(kp=kpk * K, eps0=eps_for(g, kpk), NF=3000, NB=4000, eta=eta, frac=0.9)
    return dict(kpk=kpk, g=g, eta=eta, snaps=o['snaps'], alpha=o.get('alpha', np.nan),
                c0=o['c0'])


def rise():
    jobs = [(0.003, 1.3, 0.0), (0.003, 2.0, 0.0), (0.003, 5.0, 0.0), (0.3, 5.0, 0.0),
            (0.003, 5.0, 0.02), (0.003, 5.0, 0.1)]
    with Pool(4) as p:
        res = p.map(_rise, jobs)
    np.save(os.path.join(DATA, "rise.npy"), np.array(res, dtype=object), allow_pickle=True)
    for r in res:
        print(r['kpk'], r['g'], r['eta'], r['alpha'], len(r['snaps']))


def _prof(args):
    kpk, g, k1f, eon, e0, nu = args
    o = simulate(kp=kpk * K, eps0=(e0 if e0 else eps_for(g, kpk)), k1=k1f * K if k1f else None,
                 eps_on=eon, nu=nu, NF=2000, NB=3500)
    tip = o['tip']
    sl = slice(tip - 600, tip + 80)
    d = (o['u'][sl][1:] - o['u'][sl][:-1]) / A0
    return dict(args=args, n=np.arange(tip - 600, tip + 79) - tip, stretch=d,
                u=o['u'][tip - 600: tip + 80], v=o['v'][tip - 600: tip + 80],
                alpha=o.get('alpha', np.nan), eps0=o['eps0'], eps_e=o.get('eps_e', np.nan),
                pinned=o['pinned'][tip - 600: tip + 80])


def profiles():
    jobs = [(0.003, 5.0, None, None, None, 0.0), (0.03, 5.0, None, None, None, 0.0),
            (0.3, 5.0, None, None, None, 0.0),
            (0.003, None, 0.25, 8e-4, 2.4e-3, 0.0), (0.003, None, 0.25, 8e-4, 2.4e-3, 0.3),
            (0.003, None, 0.25, 8e-4, 2.4e-3, 1.0), (0.003, None, 0.9, 8e-4, 4.0e-3, 0.0)]
    with Pool(4) as p:
        res = p.map(_prof, jobs)
    np.save(os.path.join(DATA, "profiles.npy"), np.array(res, dtype=object), allow_pickle=True)
    for r in res:
        print(r['args'], r['alpha'], r['eps_e'])


def _xt(args):
    name, kw = args
    o = simulate(snap_dt=0.25, **kw)
    fu = o['frames_u'].astype(np.float32)
    st = (fu[:, 1:] - fu[:, :-1]) / A0
    np.savez_compressed(os.path.join(DATA, f"xt_{name}.npz"), stretch=st.astype(np.float32),
                        u=fu, v=o['frames_v'].astype(np.float32), snaps=o['snaps'],
                        frame_dt=o['frame_dt'], NF=o['NF'], c0=o['c0'], k=o['k'], k1=o['k1'],
                        kp=o['kp'], d_on=o['d_on'], eps0=o['eps0'],
                        alpha=o.get('alpha', np.nan), u_init=o['u_init'].astype(np.float32))
    return name, o.get('alpha', np.nan)


XT = {
    # harmonic, kp = 0.003 k, G0/Gamma = 5 (about 0.67 c0)
    "harmonic": dict(eps0=np.sqrt(5 * 0.003) * RB / A0, NF=1500, NB=2500, frac=1.0),
    # softening, supersonic w.r.t. c1 = 0.5 c0, saturated at the speed limit
    "supersonic": dict(k1=0.25 * K, eps_on=8e-4, eps0=2.4e-3, NF=1500, NB=2500, frac=1.0),
    # softening with c1 above the limit: climbs towards c1
    "climb": dict(k1=0.9 * K, eps_on=8e-4, eps0=4.0e-3, NF=1500, NB=2500, frac=1.0),
    # stiffening, intersonic c0 < v < c1
    "stiffening": dict(k1=2.0 * K, eps_on=8e-4, eps0=4.0e-3, NF=1500, NB=2500, frac=1.0),
}


def xt():
    with Pool(4) as p:
        for r in p.map(_xt, list(XT.items())):
            print(r)


MOVIE = {
    # stiff glue: strong radiated lattice wave, for the tip-zone close-up
    "stiffglue": dict(kp=0.3 * K, eps0=np.sqrt(5 * 0.3) * RB / A0, NF=1500, NB=2500, frac=1.0),
}


def movie_runs():
    with Pool(2) as p:
        for r in p.map(_xt, list(MOVIE.items())):
            print(r)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which == "movie_runs":
        movie_runs()
    for name in ("harmonic", "softening", "rise", "profiles", "xt"):
        if which in (name, "all"):
            print("==", name, flush=True)
            globals()[name]()

