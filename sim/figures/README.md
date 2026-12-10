# MD figures and movies: atomistics against continuum and lattice theory

Velocity-Verlet MD of the 1D chain on snapping glue (same model and units as `sim/md1d.py`,
2004 Buehler–Gao preprint parameters: m = 1, k = 28.5732, a0 = 2^(1/6), r = 0.008,
kp = 0.003 k unless stated; speeds in units of c0 = sqrt(k/m)). Not part of any proof.

Reproduce (about 15 min on 4 cores; needs numpy, numba, matplotlib, ffmpeg):

    python3 runs.py all          # sweeps -> data/
    python3 runs.py movie_runs   # stiff-glue run for the lattice-wave movie
    python3 make_figures.py      # out/fig*.pdf, out/fig*.png (move to out/earlier/)
    python3 movies.py            # movies/*.mp4 (1080 x 1080, 30 fps, H.264)

`mdcore.py` is the numba engine plus the theory curves; `style.py` is the house figure style
taken from Markus's `Protein-Signature-paper/scripts/common.py` (ORBIT blues, Arial or the
metrically identical Liberation Sans, panel letter plus short title, framed legends, boxed
call-outs, left/bottom spines, every text 5.5 pt as printed, PDF + PNG).

## Book figures (out/book_fig6_*) — Sec. 6.4 of Atomistic Modeling of Materials Failure (2008)

`python3 bookfigs.py run; python3 bookfigs.py plot; python3 bookfigs.py extra`. Same parameters
and variables as the book (strain plotted as 1 + ε, x = atom index with the gripped end at 100).

* 6.11 model. 6.14 ε_e/ε0 vs α = v/c0 (kp = 0.1 k, r̂ = 0.008): MD on 1/(1+α) at every speed.
* 6.15 R(α)/R0 for kp = 2.8573: MD on the proved lattice curve (ζ1/ξ1)², which explains the
  rise above R0 near c0 that the book reported.
* 6.16 suddenly stopping crack (σ0 = 0.15, α = 0.90, stop at x = 790).
* 6.20 supersonic crack, σ0 = 0.1, kp/k = 0.1, r̂ = 0.001, El/Eg = 4: (a) α_g vs r_on, MD
  0.98, 1.47, 1.79, 1.87, 1.90, 1.92, 1.93 (book 0.98, 1.46, 1.78, 1.86, 1.88, 1.92, 1.92), with the
  lattice speed limit 2√(1 − kp r̂²/(k d_on²)) (proved; when wake bonds pass r_on it holds under the
  nearly-flat-wake hypothesis of NearFlatWake). (b) ε_t^(1), ε_t^(2), ε_t vs r_on, case 1 / case 2.
  Case-2 theory: ε^(1) = ε_on, ε^(2) = (ε0 + ε_on(1 − α_g))/2 (jump conditions; equals the book's
  printed Eq. 6.61 values), case 1 from the tip balance and one unloading shock.
* 6.21 strain sequence of the Mach 1.87 crack at r_on = 1.124 (book: Mach 1.85), waves (1), (2).
* 6.22 particle velocity of waves (1) and (2) vs α_l: u̇1 = −v ε_on, u̇2 = c_g(ε^(2) − ε0).
* new_wake_wave_amplitude: the wave behind the tip, amplitude from the R(v) theorem, no fit.
* new_speed_saturation: kp = 0.003 k softening chain saturates at the proved limit 0.8729.

## Earlier figures (out/earlier/, superseded by the book set)

1. `fig1_model` — (a) chain on snapping glue, (b) bilinear bond law (stiffening, harmonic,
   softening), (c) glue law, Γ = kp r²/2.
2. `fig2_harmonic_speed_resistance` — 8000 free + 12000 glued atoms.
   (a) speed vs G0/Γ for kp/k = 0.003, 0.03, 0.3 against the continuum v = c0 (G0−Γ)/(G0+Γ)
   and the lattice theorem. Preprint load: MD 0.4361 c0, continuum 0.4366 c0.
   MD vs lattice speed (G0(1−α)/(1+α) = R(α), R/Γ = (ζ1/ξ1)²): within 0.1 % for kp ≤ 0.03 k
   up to 0.95 c0 (0.2 % at G0/Γ = 50, still creeping up), within 0.4 % for kp = 0.3 k.
   (b) R/Γ inferred from MD vs the theorem (ζ1/ξ1)²; (c) emitted strain / continuum value vs √(R/Γ).
3. `fig3_tip_profiles` — (a) stretch profile vs n − tip; (b) cohesive zone ahead, |u|/r vs the
   continuum e^{−μη}, μ = √(kp/(k − m v²)); (c) radiated lattice wave behind the tip. Amplitude
   predicted from the theorem with no fit, (k A²/2)(2(1−cos ξ1) − ξ1 sin ξ1) = Γ(R/Γ − 1):
   stretch ripple / ε = 0.0229 (MD) vs 0.0229 (theorem) at kp = 0.003 k, 0.0710 vs 0.0713 at
   0.03 k, 0.2106 vs 0.2033 at 0.3 k. Wavenumber ξ1 = 3.1024 (theorem) vs 3.1022 (MD).
4. `fig4_from_rest` — start from rest, undamped: short start-up burst (first ~20 atoms), then
   the local speed approaches the steady value from below without overshoot. Near c0 the
   approach is slow (hundreds to thousands of bonds), which is why the high-speed points use
   8000-atom chains. With drag on every atom (end-loaded chain) the crack decelerates: no steady state.
5. `fig5_nonlinear_regimes` — bilinear bonds, εon = 8e-4. (a) speed vs ε0/εon: continuum jump
   conditions within 0.6 % below saturation (softening) and 0.5 % for the stiffening shock
   criterion above c0; saturation at 0.8583 (k1 = k/4) and 0.8601 (k1 = k/2) vs the proved
   limit 0.8729; k1 = 0.9 k climbs to 0.943 → c1 = 0.949. (b) wake strain pinned at εon in the
   saturated cracks, far beyond it in the climbing ones. (c) tip-zone stretch profiles.
6. `fig6_space_time` — bond stretch in the (n, t) plane: harmonic, softening k1 = k/4 (crack
   faster than c1), softening k1 = 0.9 k, stiffening k1 = 2k (faster than c0).
7. `fig7_viscous_wake` — softening k1 = k/4 saturated crack with bond viscosity 0, 0.3, 1:
   undamped, wake bonds dip back below d_on intermittently; viscosity removes the dips;
   speed changes by < 0.3 %.

## Movies (movies/)

* `harmonic.mp4` — crack running through the chain: atoms near the tip, stretch along the chain
  with the continuum wake strain, space-time map building up.
* `supersonic.mp4` — softening chain, crack at 0.858 c0 outruns c1 = 0.5 c0.
* `stiffglue.mp4` — kp = 0.3 k: the tip radiates the lattice wave (alternating bond lengths).
* `regimes.mp4` — harmonic, supersonic-softening and stiffening space-time maps side by side.

## Supersonic speed law (`speedlaw.py`, `two_switch.py`)

`out/new_supersonic_speed_law` (PDF, PNG). Book parameters of Fig. 6.20 (`k_p = 0.1 k`,
`r_hat = 0.001`, `E_l/E_g = 4`). **a** Crack speed `alpha_g = v/c_g` against the onset
distance `r_on`. Points: MD (`data/book_super.npy`), filled when the strain behind the tip
exceeds the onset strain. Solid line: the linear tip-to-crossing problem of the conditional
theorem `supersonic_crack_of_uniqueness_and_signs`, solved numerically for each speed with
the crossing point fixed by `e(eta_s) = d_on`; it gives `r_hat/(r_on - a_0)` as a function
of the speed alone, with no fitted parameter. Dashed: the proved speed limit. **b** Strain of
the flat wake behind the tip over the onset strain: MD and the same linear problem.
Numbers (MD / linear problem): `r_on = 1.123`: Mach 1.474 / 1.47, wake 1.169 / 1.17;
1.12325: 1.701 / 1.70, 1.113 / 1.113; 1.1235: 1.790 / 1.79, 1.091 / 1.091; 1.124:
1.867 / 1.867, 1.0667 / 1.0667; 1.1245: 1.902 / 1.903, 1.053 / 1.053.
The linear problem is a numerical solution, not a proof.
