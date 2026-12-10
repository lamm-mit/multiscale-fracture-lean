#!/usr/bin/env python3
"""MD run for the clean social movie (movie_clean.py): the book supersonic case
(Fig. 6.21 parameters: r_on = 1.124, El/Eg = 4, kp = 0.1 k, rhat = 0.001, sigma0 = 0.1),
recorded every 0.02 time units."""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from mdcore import simulate, A0, K
from bookfigs import eps0_bilinear, KP_BOOK, RHAT_S, SIG_S

ron = 1.124; eon = (ron - A0) / A0
NF, NB = 700, 500
o = simulate(k1=0.25 * K, eps_on=eon, kp=KP_BOOK, r_break=RHAT_S, eps0=eps0_bilinear(SIG_S, eon),
             NF=NF, NB=NB, T=40.0, snap_dt=0.02)
np.savez_compressed(os.path.join(HERE, "data", "clean_super.npz"), u=o['frames_u'].astype(np.float32),
                    dt=o['frame_dt'], snaps=o['snaps'], NF=NF, eps0=o['eps0'], eon=eon, rhat=RHAT_S)
s = o['snaps']
print("frames", o['frames_u'].shape, "snapped", len(s), "last", s[-1], "eps0", o['eps0'], "eon", eon)
