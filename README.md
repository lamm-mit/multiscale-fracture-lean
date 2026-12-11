# Multiscale fracture in Lean: supersonic cracks from the interatomic potential

<p align="center">
  <img src="docs/proof_graph.jpg" alt="Structure of the Lean library, from the pair potential (bottom, atomistic scale) to the supersonic theorems (top, macroscopic scale)" width="720">
</p>

<p align="center"><em>The Lean library, from the pair potential (bottom, atomistic scale) to the supersonic
fracture theorems (top, macroscopic scale). Each branch is a module; short twigs are its theorems.</em></p>

**Interactive proof explorer:** [open the 3D explorer](https://lamm-mit.github.io/multiscale-fracture-lean/explorer.html)
(source: [`docs/explorer.html`](docs/explorer.html); to view it offline, download the file and open it in a browser).
The visualization tools that produced it are in [`viz/`](viz/).

A Lean 4 / Mathlib formalization of one-dimensional dynamic fracture, from an interatomic
pair potential to crack initiation and crack speed, for the harmonic and the biharmonic
potential.

* Lean `v4.36.0`, Mathlib `v4.36.0`.
* 4489 theorems, no `sorry`, no added axioms. Every theorem depends only on Lean's three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked with
  `#print axioms` on all of them.
* Build: `lake build`.  One-command check (build, no `sorry`, standard axioms only for every
  theorem of the library): `bash scripts/check_build.sh`.

## The model

The atomistic version of the one-dimensional fracture model (after Hellan): a chain of
atoms of mass `m` and spacing `a`, nearest-neighbour bonds with a pair potential, and each
atom held to a rigid substrate by a bond of energy `γ`. The crack is the boundary between
the debonded (free) part and the bonded part. The free part is loaded to a strain `ε₀`
(force `F` in the chain).

## What is proved

### Atomistic level (exact statements about the discrete chain)

| File | Theorem | Statement |
|---|---|---|
| `Atomistic/Potential` | `harmonic`, `biharmonic` | Both potentials with their force laws; the force is proved to be the derivative of the energy (including at the onset stretch of the biharmonic potential). |
| `Atomistic/Statics` | `chainEnergy_isLeast` | For any pair potential with monotone force, the uniformly stretched chain minimises the potential energy over all configurations; the minimum is `-n (F d* - φ(d*))`. |
| | `griffith_discrete`, `griffith_harmonic` | Breaking one more substrate bond lowers the total energy iff `F d* - φ(d*) > γ`; harmonic: iff `F²/(2k) > γ`. |
| | `biharmonic_bondEnergyRelease` | Energy released per bond in the biharmonic chain above onset. |
| `Atomistic/Dynamics` | `planeWave_isChainMotion` | Plane waves solve Newton's equations of the harmonic chain whenever `m ω² = 4k sin²(qa/2)`. |
| | `dispersion_le` | No lattice wave is faster than `a √(k/m)`. |
| | `tendsto_phaseVelocity` | Phase velocity tends to `a √(k/m)` as `q → 0`. |
| | `tendsto_dispersion_continuum` | At fixed modulus and density, the lattice dispersion relation converges to `ω = √(E/ρ) |q|` as `a → 0`. |
| `Atomistic/CauchyBorn` | `strainEnergyDensity_hasDerivAt` | For any pair potential, the stress `φ'(aε)` is the derivative of the energy density `φ(aε)/a`. |
| | `latticeSoundSpeed_eq_sqrt` | `a √(k/m) = √(E/ρ)` with `E = k a`, `ρ = m/a`. |
| | `biharmonic_stress`, `biharmonic_strainEnergyDensity` | The biharmonic chain has the bilinear continuum law with moduli `k₀a`, `k₁a` and onset strain `dₒₙ/a`. |

### Continuum level (the Cauchy–Born continuum of the chain)

| File | Theorem | Statement |
|---|---|---|
| `Continuum/Wave` | `dAlembert_wave_equation` | `f(x - ct) + g(x + ct)` solves `u_tt = c² u_xx`. |
| `Fracture/Hellan` | `hellanField_bonded`, `hellanField_continuous`, `hellanField_eq_dAlembert`, `hellanField_*_strain/velocity`, `hellan_jumpConditions` | The moving-crack field: zero on the bonded part, continuous, of d'Alembert form on the free part, with strain `ε_t = ε₀ c/(c+v)` and velocity `-v ε_t` behind the tip; jump conditions at the unloading front. |
| | `windowEnergy_hasDerivAt` | Mechanical energy leaves the bar at the rate `G v`, `G = σ(ε_t)ε_t - W(ε_t) - ρ v² ε_t²/2`. |
| | `speed_eq_iff`, `speed_strictMono`, `tendsto_speed_atTop` | `G₀ (c-v)/(c+v) = Γ` has a solution `0 ≤ v < c` iff `Γ ≤ G₀`; it is `v = c (G₀-Γ)/(G₀+Γ)`, increasing in `G₀`, tending to `c`. |
| `Fracture/Harmonic` | `harmonic_crack_speed`, `harmonic_initiation` | Harmonic bar: `G(v) = (Eε₀²/2)(c-v)/(c+v)`; initiation iff `Γ ≤ Eε₀²/2`; `v = c (G₀-Γ)/(G₀+Γ)`. |
| `Fracture/Biharmonic` | `biharmonic_crack_speed` | Large-strain regime (`ε₀ ≥ 2εₒₙ`): `v = c₁ (H-Γ')/(H+Γ')`, `H = E₁ε₀²/2`, `Γ' = Γ + (E₁-E₀)εₒₙ²/2`. The limiting speed is the local wave speed `c₁`. |
| | `biharmonic_supersonic_iff`, `exists_supersonic` | Stiffening case, *under the criterion `G = Γ`*: the crack is faster than the small-strain wave speed `c₀` iff `Γ'(c₁+c₀) < H(c₁-c₀)`, and such loads exist. The snapping rule gives a different criterion above `c₀`, `G = Γ + D(v)`; see the section on `R(v)` below. |
| | `biharmonic_crack_speed_small` | Small-strain regime (`ε₀ ≤ εₒₙ`): harmonic result with `E₀`, `c₀`. |
| `Fracture/BiharmonicMixed` | `mixed_energyBalance`, `mixed_crack_speed`, `mixed_valid_iff` | Intermediate regime (stiffening, unloading wave crosses the onset strain and splits into two fronts): harmonic formula with `E₀`, `c₀` and effective strain `ε_eff = εₒₙ + (c₁/c₀)(ε₀-εₒₙ)`. |
| `Fracture/LatticeConsistency` | `hellan_newton_mid`, `hellan_newton_far` | The continuum field sampled on the lattice satisfies Newton's equations exactly, for any pair potential, at every atom away from the unloading front and the tip. |

### The fracture resistance R(v), derived from the bond-snapping rule

Up to here the tip criterion `G = Γ` is an energy statement. The atomistic rule is local:
a substrate bond (spring `k_p`) snaps when its stretch reaches `r`. These files derive the
energy criterion from that rule. The bonded part is the Cauchy–Born continuum of the chain
on the elastic foundation `κ = k_p/a`, `ρ u_tt = σ(u_x)_x - κ u`, and the crack runs
steadily, `u = U(x - vt)`.

| File | Theorem | Statement |
|---|---|---|
| `Fracture/CohesiveZone` | `cohesive_energy_criterion` | **Any material** (any `W` with `W' = σ`), any steady profile of the bonded part that decays ahead of the tip (kinks allowed): `σ(ε_t)ε_t - W(ε_t) - ρv²ε_t²/2 = κ U(0)²/2`. With the tip bond at its snapping stretch this is `G(v) = κ r²/2 = Γ`, so `R(v) = Γ` at every such speed. |
| | `cohesive_energy_criterion_front`, `shock_flux_eq` | Same with a front at distance `ℓ` ahead of the tip beyond which the chain is at rest: `G = κ U(0)²/2 + G(ε(ℓ))`; for a shock the extra term is the area between the Rayleigh line and the stress–strain curve. |
| | `tip_strain_continuous` | Where the momentum flux `σ(ε) - ρv²ε` is strictly monotone, the strain is continuous at the tip, so the tip strain of the free part is the tip strain of the bonded part. |
| | `travellingProfile_pde` | The travelling profile solves the equation of motion of the bonded part. |
| | `harmonicProfile_*`, `harmonic_snapping_energy` | Harmonic chain: the profile exists and is explicit, `U = -r exp(-μξ)`, `μ²(E - ρv²) = κ`; `G = κ r²/2`. The zone width `1/μ` shrinks to zero as `v → c`. |
| | `snapping_crack_speed` | Harmonic chain, no energy criterion assumed: far field and bonded zone fit together at the tip with the tip bond at stretch `r` iff `Γ ≤ G₀` and `v = c (G₀-Γ)/(G₀+Γ)`, `Γ = κ r²/2`. |
| `Fracture/CohesiveBiharmonic` | `biharmonic_flux_strictMono` | Bilinear chain, crack slower than both wave speeds: the flux is strictly monotone (strain continuous at the tip). |
| | `biharmonic_snapping_energy_lower` | Tip strain below the onset strain (includes the softening chain with a stiff zone at the tip, the supersonic case of the paper): harmonic zone with `E₀`, `G = Γ`. |
| | `intersonic_snapping_energy`, `shock_dissipation_pos`, `exists_intersonic_crack`, `intersonic_criterion_iff` | **Stiffening chain, `c₀ < v < c₁`.** The chain ahead cannot be reached by a wave; the bonded part is at rest up to a shock front running with the tip (explicit profile, front distance `ℓ = arsinh(μ₁ r/ε_s)/μ₁`). Then `G = Γ + D(v)`, `D(v) = (E₁-E₀)(ρv²-E₀)εₒₙ²/(2(E₁-ρv²)) > 0`: the resistance exceeds the bond energy by the shock dissipation. Such cracks exist for every `c₀ < v < c₁`; their speed solves `(E₁ε₀²/2)(c₁-v)/(c₁+v) = Γ + (E₁-E₀)²εₒₙ²/(2(E₁-ρv²))`. |
| `Fracture/CohesiveKink` | `kink_energy`, `exists_kink_snapping` | Bilinear chain, crack slower than both wave speeds, tip strain above the onset strain: explicit profile with a kink where the strain crosses `εₒₙ`; for every `r ≥ εₒₙ/μ₀` a kink distance exists with the tip bond at stretch `r`, and `G = Γ`. |

Summary: **`R(v) = Γ = k_p r²/(2a)` for every crack that is slower than the wave speed of
the bonded chain ahead of it** (harmonic; bilinear stiffening below `c₀`; bilinear
softening below the local speed, including speeds above the far-field wave speed).
**`R(v) = Γ + D(v)` for the stiffening chain between `c₀` and `c₁`.** The earlier theorem
`exists_supersonic` used `G = Γ` in that range; it remains a correct statement about that
criterion, but the snapping rule does not give that criterion there.

#### Numerical check against the Newtonian lattice (`sim/`, not part of the proof)

Velocity-Verlet runs of the chain with snapping substrate springs (`k = m = a = r = 1`,
3000 free + 3000 bonded atoms). `R/Γ` is inferred from the measured speed through
`R = G₀ (1-α)/(1+α)`, `α = v/c`.

| `k_p/k` | `G₀/Γ = 2` (`α ≈ 0.33`) | `G₀/Γ = 5` (`α ≈ 0.67`) | `G₀/Γ = 20` (`α ≈ 0.90`) |
|---|---|---|---|
| 0.001 | 1.0002 | 1.0003 | 1.003 |
| 0.01 | 1.002 | 1.003 | 1.024 |
| 0.1 | 1.015 | 1.027 | 1.17 |
| 1 | no propagation (lattice trapping) | 1.21 | 1.67 |

The lattice approaches `R = Γ` as the substrate springs get soft compared with the chain
springs (wide cohesive zone), and departs from it as `k_p/k` grows and as `v → c` (the
zone width `√((E-ρv²)/κ)` falls below the lattice spacing). This is the rise of `R` near
`c₀` reported in the paper.

Stiffening lattice (`k₁ = 4k₀`, `k_p = 0.01`, `εₒₙ = 0.05`), measured speed against the
two criteria (`c₀ = 1`, `c₁ = 2`):

| `ε₀` | lattice | `G = Γ + D(v)` (shock) | `G = Γ` |
|---|---|---|---|
| 0.12 | 1.051 | 1.056 | 1.068 |
| 0.15 | 1.283 | 1.285 | 1.349 |
| 0.2 | 1.493 | 1.500 | 1.606 |
| 0.3 | 1.688 | 1.694 | 1.815 |
| 0.5 | 1.836 | 1.830 | 1.931 |
| 1.0 | 1.918 | 1.920 | 1.983 |

### The steady crack in the discrete lattice (`Atomistic/LatticeCrack`, exact, no continuum)

A steady crack at `w` lattice spacings per unit time is a motion `u_n(t) = U(n - wt)`
(`SteadyLatticeCrack`, `SteadyLatticeCrack.newton`), with profile equation
`m w² U'' = k (U(η+1) - 2U(η) + U(η-1)) - k_p U · [η > 0]`.

| Theorem | Statement |
|---|---|
| `SteadyLatticeCrack.flux_eq` | **Exact first integral of the lattice.** With `J(η) = m w² U'²/2 - k ∫_{η-1}^{η} (U(s+1)-U(s)) U'(s) ds + k (U(η)-U(η-1))²/2` and the chain at rest far ahead: `J(η) = -k_p U(0)²/2` for all `η ≤ 0`. |
| `latticeFlux_wake` | For the wake `ε η + c + A cos(ξη + φ)` with `m w² ξ² = 2k(1 - cos ξ)` (a lattice wave whose phase velocity is the crack speed): `-J = (k - m w²)ε²/2 - (kA²/2)(2(1-cos ξ) - ξ sin ξ)`. |
| `lattice_energy_balance` | **Any steady lattice crack** that approaches such a wake behind the tip, with the tip bond at its snapping stretch `r`: `(k - m w²)ε²/2 = k_p r²/2 + (kA²/2)(2(1-cos ξ) - ξ sin ξ)`. Macroscopic energy release per bond = bond energy + energy radiated as a lattice wave. |
| `radiation_coeff_pos`, `lattice_resistance_ge` | The radiation term is positive for `0 < ξ < 2π`, so in the lattice `R(v) ≥ Γ`, with equality iff no wave is radiated. |

This is why the lattice `R(v)` lies above the continuum value `Γ`: the difference is
exactly the radiated wave. The amplitude of that wave, and with it `R(v)`, is the
Wiener–Hopf step below.

### The exact lattice resistance R(v) (`WienerHopf/`, proved)

**Theorem (`LatticeCrackSolution.resistance`, `resistance_ratio`, `radiated_wave`; headline
`lattice_crack_resistance` in `Main`).** Let `U` be a steady crack profile of the
Newtonian chain (`SteadyLatticeCrack`) with the tip bond at its snapping stretch,
`U(0) = -r`, such that for some `C`, `δ > 0`

* ahead of the tip `|U|, |U'| ≤ C e^{-δη}`,
* behind the tip `U` and `U'` approach the wake `ε η + c₀ + A cos(ξ₁ η + φ)` and its
  derivative within `C e^{δη}`, where `ξ₁ ≠ 0` and `m w² ξ₁² = 2k(1 - cos ξ₁)`.

Let `ζ₁` be real with `k_p + 2k(1 - cos ζ₁) = m w² ζ₁²`, and `k_p ≠ 0`. Then

  `(k - m w²) ε²/2 = (k_p r²/2) (ζ₁/ξ₁)²`,  that is  **`R(v)/Γ = (ζ₁/ξ₁)²`**,

and the energy radiated per bond is `(kA²/2)(2(1-cos ξ₁) - ξ₁ sin ξ₁) = Γ ((ζ₁/ξ₁)² - 1)`.

`ξ₁` is the wavenumber of the free chain, `ζ₁` that of the bonded chain, whose phase
velocity equals the crack speed. No continuum limit is taken. As `k_p/k → 0`, `ζ₁ → ξ₁`
and `R → Γ`, the cohesive-continuum result above.

| File | Content |
|---|---|
| `WienerHopf/Laplace` | One-sided transform `lap f ξ = ∫₀^∞ f(s) e^{iξs} ds`: convergence, bound `C/(Im ξ - a)`, derivative rule, analyticity. |
| `WienerHopf/Transform` | `lap_symbol`: the transformed lattice equation on a half-line, `(q + h(ξ)) lap V = tip data`, `h(ξ) = k(2 - e^{iξ} - e^{-iξ}) - m w² ξ²`. |
| `WienerHopf/Equation` | `wienerHopf_equation`: `h G = -(k_p + h) F₊(-ξ)` on `0 < Im ξ < δ`, with `F₊`, `G` the transforms ahead of and behind the tip. |
| `WienerHopf/Wake` | `lap_wake`: transform of the wake in closed form. |
| `WienerHopf/Entire` | `Ψ = F₊ · N` (`N = ξ²(ξ² - ξ₁²) G`, continued through the wake) is analytic on `Im ξ > -δ`; the equation holds on the whole strip (`key_identity`, identity theorem); `Ψ` is even there (`Psi_even`) and vanishes at `±ζ₁` (`Psi_zero`). |
| `WienerHopf/Liouville` | `quadratic_of_growth`: an entire function of at most quadratic growth with zeros `±ζ` is `c(ξ² - ζ²)` (Liouville). `hsym_div_tendsto`: `h(ξ)/ξ² → k - m w²`. |
| `WienerHopf/Resistance` | Gluing `Ψ` with its reflection to an entire function, growth bound, `E = c(ξ² - ζ₁²)`; `ξ → i∞` gives `c = -U(0)²`; `ξ → 0` gives `k_p ∫₀^∞ U = -(k - m w²) ε` (`fwd_zero`); the theorem. |

The proof does not construct the Wiener–Hopf factorization of the kernel; it uses only
that the product of the two transforms is entire, even and of quadratic growth.

Numerical check (`sim/slepyan.py`, not part of the proof): `k_p/k = 0.1`: formula 1.0147
vs 1.0148 measured at `0.33c`, 1.1676 vs 1.1676 at `0.89c`; `k_p/k = 1`: 1.679 vs 1.670 at
`0.85c`.

What the theorem assumes: it is a statement about every steady solution in the class
above. For `k/4 ≤ m w² < k` such a solution is proved to exist (next section). If the free
chain has several real wavenumbers at the crack speed (lower speeds) the wake has several
waves; that case is `GenCrack.resistance` below.

### Existence of the steady lattice crack (`WienerHopf/Existence`, proved)

`steady_crack_exists` (headline `lattice_crack_exists` in `Main`): for `k > 0`, `k_p > 0`,
any tip stretch `r` and any speed with `k/4 ≤ m w² < k`, there are `U, U', U''` and
constants with `LatticeCrackSolution k m k_p w r ε c₀ A ξ₁ φ C δ U U' U''`, `ξ₁` the free
wavenumber. That is: `u_n(t) = U(n - w t)` solves Newton's equations of the chain with the
substrate springs acting exactly ahead of the tip, `|U|, |U'| ≤ C e^{-δη}` ahead,
`|U - (ε η + c₀ + A cos(ξ₁ η + φ))| ≤ C e^{δη}` behind (same for `U'`), and `U(0) = -r`.
Together with the resistance theorem: this solution has `(k - m w²) ε²/2 = R(v)`.

The proof is Slepyan's Wiener–Hopf construction, carried out in full:

* `Roots`, `Kernel`: the real zeros of the two symbols, their signs and simple-ness
  (`kernelData_of_speed`); the kernel `M = G₂ / (H₄ (ξ² + 1))` after dividing out the real
  zeros is positive on the real axis, tends to 1, and has an analytic logarithm with a
  `K/(1 + x²)` bound on a strip (`KernelData.kernel_strip`).
* `Contour`, `Inversion`, `Factor`: Cauchy's theorem on horizontal strips, Fourier inversion
  (from Mathlib), and the factorization `log M = Λ₊ + Λ₋` with `Λ₊` analytic and bounded
  above the strip's lower edge and `Λ₋` below its upper edge (`KernelData.factorization`).
* `LineTransform`, `Profile`, `Solution`, `SolutionEq`: the transform
  `Φ = -k_p U⁺ / h`, `U⁺ = c / ((ξ + i) M₊)`, the profile as an inverse transform on a line
  just below the real axis, differentiation under the integral, exponential decay ahead,
  and the lattice equation of motion off the tip (`WHData.U1cF_hasDerivAt`), obtained from
  an integrated balance identity and two contour shifts to `±i∞`.
* `WakeInv`, `WakeShift`, `WakeBehind`, `WakeEstimate`: the poles of `Φ` at `0` (double)
  and `±ξ₁` are split off (`pole_split`) with explicit inverse transforms; the remainder is
  analytic on a strip and its inverse transform is moved to the upper edge, which gives the
  wake with an exponentially small error (`WHData.wake`), with `ε = -k_p/(k - m w²)` before
  normalisation.
* `Existence`: real parts, amplitude–phase form of the wake, `U(0) ≠ 0` (from the
  resistance identity, since `ε ≠ 0`), rescaling to `U(0) = -r`.

Not part of this theorem: admissibility, that is, that the bonds ahead of the tip stay
below the snapping stretch. It is proved separately for weak pinning (next section); for
general `k_p` see "What is NOT proved".

### Admissibility for weak pinning (`WienerHopf/Weak*`, `ProfileTransform`)

`steady_crack_admissible`: for every `k > 0` and every speed with `k/4 ≤ m w² < k` there
is a threshold `k_p⁰ > 0` such that for all `0 < k_p < k_p⁰` and all `r ≠ 0` a steady
lattice crack exists whose tip spring is at stretch `|r|` and whose springs ahead of the
tip are all strictly below `|r|` (`Admissible |r| U`). `weak_pinning_snapping_crack` adds
that this profile has `R = latticeResistance` and that `u_x(t) = U(x - w t)` is an exact
solution of Newton's equations of the lattice with irreversibly snapping springs.
The threshold `k_p⁰` depends on `k` and `m w²` and is not explicit (it comes from
compactness constants).

Proof (a perturbation about an explicit profile; for small `k_p` the profile ahead is
`e^{-βη}` up to `O(k_p)`):
* `WeakRoots`: the bonded symbol has a purely imaginary root `iβ`, `β² ≤ k_p/(k - m w²)`,
  `k_p ≤ 2kβ²`.
* `WeakKernel`: the kernel with the factor `(ξ²+β²)` removed, `Ered`, is zero-free on a
  strip whose width does not depend on `k_p`, and `|log Ered| ≤ c k_p/(1+|ξ|²)` there
  (maximum modulus near the roots, explicit algebra far away).
* `WeakFactor`: the plus part `ℓ₊` of `log Ered` satisfies `|ℓ₊| ≤ c k_p`, `ℓ₊(0)` real,
  `|x ℓ₊(x)| ≤ c k_p` on the real axis.
* `WeakProfile`: an explicit Wiener–Hopf factorisation (`WHData`) with
  `L₊ = ℓ₊ + log((ξ+iβ)/(ξ+i))`; the normalised transform is
  `iβ e^{ℓ₊(0)-ℓ₊(x)}/(x+iβ)`, whose real part is between 0 and `2e²β²/(x²+β²)` once
  `k_p` is small against `β ~ √k_p`.
* `ProfileTransform`: for any `WHData`, the one-sided transform of the constructed
  profile on the real axis equals that expression (`WHData.lap_UcF_real`).
* `WeakAdmissible`: combines these with the positive-definiteness criterion
  (`admissible_of_transform`).

### Uniqueness of the steady crack (`WienerHopf/Unique`)

`steady_crack_unique`: for `k/4 ≤ m w² < k` and `k_p > 0`, two steady lattice cracks
(exponential decay ahead of the tip, one-wave wake behind) with the same tip stretch `r`
have the same profile. So the steady crack at a given speed is determined by `r`, including
its wake. Proof: the difference has tip stretch zero; then the Liouville argument gives
`Ψ ≡ 0`, so one of the two half-line transforms vanishes identically (identity theorem),
the profile vanishes on one side of the tip (Fourier inversion, `eq_zero_of_lap_line`), and
the advance-delay equation propagates the zero one lattice spacing at a time
(`LatticeCrackSolution.eq_zero_of_tip_zero`).

Consequence, `weak_pinning_all_admissible`: for `0 < k_p < k_p⁰` *every* steady crack with
`r ≠ 0` is admissible, not only the constructed one.

### Admissibility for soft glue, explicit threshold (`WienerHopf/Soft*`, `CosSqrt`, `SlopeInt`)

`soft_glue_admissible`: for every `k > 0`, every speed with `k/4 ≤ m w² < k` (half the
sound speed up to the sound speed), every pinning stiffness `0 < k_p ≤ k/1000` and every
`r ≠ 0`, the lattice has a steady crack with tip stretch `r` whose springs ahead of the tip
are all strictly below `|r|`. `soft_glue_snapping_crack` adds that it is an exact solution
of the irreversibly snapping lattice with `R = latticeResistance`, and
`soft_glue_all_admissible` (with uniqueness) that *every* steady crack in this range is
admissible. The threshold `k/1000` is explicit and uniform in the speed; it is not sharp
(numerically the crack is admissible for all `k_p ≤ k` and beyond).

**Threshold raised to `k/200`** (`WienerHopf/SoftMid`, `SoftNorms2`, `SoftAdmissible2`,
`SoftSign2`): `soft_glue_admissible_sign_200`, `soft_glue_admissible_200`,
`soft_glue_snapping_crack_200`, `soft_glue_all_admissible_200`, `soft_glue_strain_sign_200`
and `subdon_speed_limit_soft_200` are the same statements for every `0 < k_p ≤ k/200`
(so they cover `k_p = 0.003 k`, the value used in the molecular-dynamics runs this project
compares with; they do not cover `k_p = 0.01 k` or `0.1 k`). What changed: between the near
zone and `s = ξ² = 39` the kernel term is bounded with the mean value theorem
(`SoftData.mid_T`, using `0 ≤ Ψ' ≤ 7.693/k`, `SoftData.Psi1_range`) instead of the crude
tail bound; beyond `s = 39` the chain symbol is small (`Gf0_le_far`, `G ≤ 0.0585 k`);
this brings the bound for `x ℓ₊(x)` from `24.2 k_p/k` to `13.5 k_p/k`
(`SoftData.mul_lap_le2`), and the sign argument is used with its full room
(`WeakStrip.Up_re2`, `15/16 β` instead of `3/4 β`). The first set-up stops near `k/200` because it uses `β² ≤ 1/4`, which only follows from
`k_p ≤ k/192` when the speed is near the sound speed.

**Threshold raised to `k/100`** (`WienerHopf/SoftG3`, `SoftPsi3`, `SoftEnv3`, `SoftMid3`,
`SoftInt3`, `SoftNorms3`, `SoftAdmissible3`, `SoftSign3`): `soft_glue_admissible_sign_100`,
`soft_glue_admissible_100`, `soft_glue_snapping_crack_100`, `soft_glue_all_admissible_100`,
`soft_glue_strain_sign_100` and `subdon_speed_limit_soft_100` are the same statements for
every `0 < k_p ≤ k/100` (so they cover `k_p = 0.003 k` and `k_p = 0.01 k`; they do not cover
`k_p = 0.1 k`, the value of the supersonic runs). What changed: the near-zone estimates are
extended to `s ≥ -7/20` (`β² ≤ 7/20`, `SoftData3.beta_sq_le`; constant `34/33` in
`cq_mul_abs_le3`); on `s ≤ 16.81` the kernel denominator has the sharper lower bound
`Φ₀ ≥ 0.02476 k` (`SoftData3.Phi0_low3`, from `sin 2.05` and `cos 2.05` enclosed by Taylor
polynomials), which gives `|T| ≤ 0.623/k` there (`SoftData3.near3`) and `D_c ≤ 4.67/k`;
and the norms of `log E` are integrated on four zones `[0, 4.1]`, `[4.1, 4.5]`,
`[4.5, 6.25]`, `[6.25, ∞)` (`int_even_four`, `SoftData3.norm_A12` to `norm_B22`). The bound
for `x ℓ₊(x)` becomes `8.85 k_p/k` (`SoftData3.mul_lap_le2`); the sign argument needs
`8.85 k_p/k ≤ (15/16) β` and `k_p ≤ 0.925 k β²` (`SoftData3.kp_le_beta2`). The margin left
is about 10% in the constant, so this set-up does not reach much beyond `k/100`.
The explicit stretch bound (`soft_glue_stretch`, `biharmonic_crack_exists_explicit`) still
has the old threshold `k/1000`.

How the proof goes (all on the real axis, no compactness constants in the final bound):

* `SoftKernel`: with `s = ξ²`, `G(s) = 2k(1-cos√s)/s`, `Ψ(s) = (s-ξ₁²)/(m w² - G(s))`, the
  reduced kernel is `E(ξ) = 1 - k_p Ψ[ξ², ζ₁², -β²]` (second divided difference;
  `KernelData.Ered_eq`). This form has no cancellation and is uniform up to the sound speed.
* `CosSqrt`, `SlopeInt`, `SoftG`, `SoftPsi`, `SoftEnv`: derivative bounds for `cos√s` (ODE
  and a Sonin-type bound), divided differences as integrals, and from them explicit
  envelopes for `E - 1` and its derivative near the origin and in the tail.
* `SoftInt`, `SoftNorms`: with `ℓ = log E` on the real axis and `w = 1.0025 k_p/k`:
  `∫|ℓ| ≤ 19.62 w`, `∫ℓ'² ≤ 213.5 w²`, `∫(tℓ)² ≤ 328 w²`, `∫((tℓ)')² ≤ 5706 w²`.
* `SoftPhase`, `SoftTail`, `SoftMu`: Plancherel for the inverse transform, the split
  `∫₀^∞|λ| ≤ √S‖λ‖₂ + ‖sλ‖₂/√S`, and the identity for `x ℓ₊(x)` with a Lorentzian of
  arbitrary width (`mul_lap_identity`).
* `SoftStrip`: the qualitative strip estimates needed by the Wiener–Hopf construction for
  every `k_p` in the range (`WeakData.exists_strip`, by compactness; these constants do not
  enter the threshold).
* `SoftAdmissible`: `|ℓ₊(x)| ≤ 1/4` and `|x ℓ₊(x)| ≤ 24.2 k_p/k ≤ (3/4)β` on the real axis
  (using `k_p ≤ 0.875 k β²`), hence `Re U⁺ ≥ 0` (`WeakStrip.Up_re'`) and admissibility by
  the positive-definiteness criterion.

### Glue `k/10`, fast cracks: admissibility without a smallness condition (`WienerHopf/SoftGen`, `Sup*`)

`glue_tenth_admissible_sign`: for `k_p = k/10` (the glue of the supersonic runs in the book)
and every speed with `0.81 k ≤ m w² ≤ 0.98 k` (0.90 to 0.99 of the sound speed of the chain;
Mach 1.8 to 1.98 against a wake that is four times softer), and every `r ≠ 0`, the harmonic
chain has a steady crack with tip stretch `|r|` whose springs ahead of the tip are all strictly
below `|r|`, with `ε r > 0`. No interval arithmetic and no certificates: the proof is the
soft-glue proof with all constants redone for a glue that is not small.

* `SoftGen`: the divided-difference bounds of `SoftG3`/`SoftPsi3` on a general range.
* `SupKernel`, `SupTail` (`SupKData`): roots (`β ≤ 1`, `ξ₁² ≤ 16`, `ζ₁² ≤ 5.07`), the reduced
  kernel `E = 1 - k_p T` with `|k_p T| ≤ 0.045` on the whole axis and its tail.
* `SupNorms`, `SupWeight`: `∫|ℓ| ≤ 0.41`, `∫ℓ'² ≤ 0.00615`, `∫(tℓ)² ≤ 0.1208`,
  `∫(ℓ + tℓ')² ≤ 0.1906` for `ℓ = log E` (these bounds are crude: the true values are about
  ten times smaller).
* `SupFactor`: the logarithm of the kernel on a strip without a smallness condition
  (`SupKData.strip`, from the general `KernelData.kernel_strip`), the Wiener–Hopf data
  (`SupKData.whData_le`) and the explicit bound `|ℓ₊| ≤ 0.079` on the closed upper half plane
  (`SupKData.lap_le`).
* `SupFar`: the far-field expansion of the kernel with the hypotheses it really uses
  (`far_T_gen`), the identity `ζ₁² - ξ₁² - β² = k_p Ψ[ζ₁², -β²]` (`SupKData.p_eq`) and the
  decay of `ξ (log E + a/(ξ²+1))` on the strip (`SupKData.strip2`).
* `SupAhead`: `|x ℓ₊(x)| ≤ 0.288 ≤ (15/16) β` (`SupKData.mul_lap_le`, `beta_ge`), hence
  `Re U⁺ ≥ 0` and admissibility.

This is the tip of the supersonic crack treated analytically; it is a building block for a
proof of the supersonic crack on a whole range of speeds without certificate boxes, which is
**not finished** (the stiff-to-soft junction behind the tip is open). For that proof the
library also has `Fracture/StrainIntegral` (momentum and strain integral identities of a
steady crack for any pair potential) and `Fracture/TentContraction` (the wake is fixed by the
strain on one lattice spacing, `strain_stable`; monotonicity is inherited, `wake_monotone`).

### Closing the 1D gaps: several waves, explicit R(v), biharmonic lattice

* **Any number of waves** (`WienerHopf/General`, `GeneralResistance`). `GenCrack` is a
  steady lattice crack whose field ahead is a finite sum of waves `Σ B_j cos(ζ_j η + ψ_j)`
  plus an exponentially small remainder, and whose wake is `ε η + c₀ + Σ A_j cos(ξ_j η + φ_j)`
  plus an exponentially small remainder. `GenCrack.resistance`:

      (k - m w²) ε² · Π ζ_j² · Π ξ_j²  =  k_p r² · Π_{z ∈ Z} z²

  where `Z` is the set of the remaining positive real wavenumbers (bonded-chain roots not
  among the `ζ_j`, free-chain roots not among the `ξ_j`), with `|Z|` equal to the number of
  waves present. With no wave ahead and one behind this is `R/Γ = (ζ₁/ξ₁)²`. This is the
  low-speed (several-wave) regime as a theorem about the steady problem.
* **`R(v)` as an explicit function** (`WienerHopf/Roots`). For `k/4 ≤ m w² < k` (crack
  speed between half the sound speed and the sound speed) `root_structure` proves that the
  free chain has exactly one positive wavenumber `ξ₁` with phase velocity `w`, the bonded
  chain exactly one, `ζ₁`, and `ζ₁ > ξ₁`. So `latticeResistance k m k_p w r
  = (k_p r²/2)(ζ₁/ξ₁)²` is a function of the atomistic parameters and the speed alone;
  `lattice_resistance_explicit` says every steady solution has this energy release, and
  `latticeResistance_gt` says `R(v) > Γ`: the lattice crack always radiates.
* **Biharmonic lattice** (`Fracture/BiharmonicLattice`). For any pair potential the
  steady lattice crack has an exact first integral (`nlFlux`,
  `SteadyNonlinearCrack.flux_eq`). For the bilinear potential with the wake on the upper
  branch, `biharmonic_lattice_energy_balance`:

      (k₁ - m w²) ε²/2 - (k₁ - k₀) d_on²/2  =  k_p r²/2 + (k₁ A²/2)(2(1 - cos ξ) - ξ sin ξ)

  (released energy = bond energy + radiated wave), `biharmonic_lattice_resistance_ge`
  (`R ≥ Γ`), and `SteadyNonlinearCrack.harmonic_of_le`: if no bond stretches past `d_on`
  the solution is a harmonic one and the exact formula above applies with `k = k₀`.

### The transient snapping chain (`Atomistic/SnappingChain`, proved)

No steadiness assumed. A finite chain with bonds `k`, substrate springs `k_p` that snap
irreversibly the first time their stretch reaches `r` (`IntactSince`), arbitrary external
forces, started at time 0 from any state. The energy account counts a snapped spring with
its bond energy `k_p r²/2`.

* `SnappingChain.energy_hasDerivWithinAt`: the right derivative of the total energy is the
  power of the external forces, at every time, through any number of snapping events
  (the account is continuous at a snap, `springEnergy_continuousOn`).
* `SnappingChain.energy_conserved`: without external forces the account is constant.
* `SnappingChain.broken_le`: without loading at most `E(0)/(k_p r²/2)` springs ever snap
  (crack arrest). `SnappingChain.broken_le_of_power`: with external power at most `P`,
  `n(t) · k_p r²/2 ≤ E(0) + P t`, so the average crack speed is at most `P/(k_p r²/2)`.

This bounds the crack started from rest from above by energy alone. It does not show that
it approaches the steady crack.

### Soft glue: lattice resistance = continuum value + small radiation (`WienerHopf/SoftResistance`)

`soft_glue_resistance`: for `k/4 ≤ m w² < k` and `0 < k_p ≤ k/400`, with `Γ = k_p r²/2`
(the resistance of the Cauchy–Born continuum),

    Γ  ≤  R_lattice  ≤  Γ · (1 + (k_p/k) · C(v)),   C(v) = k/(12(k - m w²)) · (k/(k - m w²) + 7.32).

So the energy radiated into the wake is at most `Γ (k_p/k) C(v)`: it vanishes linearly with
the glue stiffness at fixed speed (the constant grows as the speed approaches the sound
speed). `biharmonic_soft_glue_resistance` carries this over to the bilinear lattice for tip
stretch `|r| ≤ r₀`, where no bond passes `d_on`. When bonds do pass `d_on` the same
statement is **not** proved (see the limitations).

### Biharmonic lattice with small tip stretch (`Fracture/BiharmonicExistence`, proved)

`biharmonic_crack_exists`: for the bilinear lattice (`k₀` below `d_on`, any `k₁` above) at
a speed with `k₀/4 ≤ m w² < k₀` there is `r₀ > 0`, proportional to `d_on`, such that for
every tip stretch `|r| ≤ r₀` a steady crack exists, no bond is stretched beyond `d_on`, and
the energy release is `latticeResistance k₀ m k_p w r`. So in this regime the biharmonic
lattice problem is closed: existence and exact `R(v)`. For larger `r/d_on` bonds behind the
tip pass `d_on`; that case is not covered.

### The local sound speed governs the tip (`Fracture/BiharmonicLocal`, proved)

* `LatticeCrackSolution.mw_sq_lt`, `steady_crack_subsonic`: every steady crack of the
  harmonic lattice has `m w² < k`, that is `w < √(k/m)`. No steady crack runs at or above
  the sound speed of the stiffness that the bonds at the tip see.
* `supersonic_lattice_crack`: bilinear lattice with small-stretch stiffness `k₀` and
  large-stretch stiffness `k₁`. For `k₀/4 ≤ m w² < k₀` and `k₁ < m w²` the speed satisfies
  `√(k₁/m) < w < √(k₀/m)` (faster than the sound speed of the large-stretch stiffness,
  slower than that of the small-stretch stiffness), and there is `r₀ > 0` such that for
  every tip stretch `|r| ≤ r₀` a steady crack of the bilinear lattice exists, no bond is
  stretched beyond `d_on`, and the energy release is `latticeResistance k₀ m k_p w r`.
  So the resistance and the speed limit are set by the stiffness at the tip alone; `k₁`
  does not enter. Scope: `r₀` is not explicit here (for soft glue see `biharmonic_crack_exists_explicit` below), and the steady solution has all bonds below
  `d_on`. The loaded far field of a softening material, where bonds are stretched beyond
  `d_on`, is not part of this lattice theorem (it is in the continuum theorems; in MD,
  `sim/md1d.py`, the tip-zone bonds stay below `d_on` in this regime while the far-field
  bonds do not).

### Speed limit of the crack whose bonds stay below `d_on` (`Fracture/SpeedLimit`, proved)

Found with the simulator (`sim/md_explore.py`, below) and then proved.

* `LatticeCrackSolution.strain_le`, `.le_strain`: far behind the tip the bond stretch
  oscillates about the emitted strain `ε`, so if every bond stretch of a steady crack is at
  most `d`, then `ε ≤ d` (and the same from below).
* `subdon_speed_limit`: a steady crack of the harmonic lattice (`k/4 ≤ m w² < k`, tip
  stretch `r ≠ 0`) all of whose bond stretches are at most `d_on` in absolute value has
  `k_p r² < (k - m w²) d_on²`. `subdon_speed_lt`: equivalently
  `w < √((k - k_p r²/d_on²)/m)`, the sound speed times `√(1 - k_p r²/(k d_on²))`.
  `subdon_speed_limit_tensile`: the same with only stretches (not compressions) bounded
  by `d_on`, under the extra hypothesis `0 ≤ ε`. For soft glue the hypothesis is proved:
  `soft_glue_strain_sign` (`k_p ≤ k/1000`: `ε r > 0` for every steady crack, i.e. a crack
  opened by tension emits tensile strain) and `subdon_speed_limit_soft` (tip stretch
  `r > 0`, no bond stretched beyond `d_on`, compressions unrestricted ⇒
  `k_p r² < (k - m w²) d_on²`). Both also hold for `k_p ≤ k/100` (`soft_glue_strain_sign_100`,
  `subdon_speed_limit_soft_100`). For stiffer glue the sign of `ε` is not derived.

Meaning: in the softening bilinear lattice, a crack whose tip-zone bonds stay on the stiff
branch cannot be faster than this limit, whatever the load. In the simulations the speed
saturates just below it (next section). That the limit is reached, up to an explicit
factor, is the next section.

### The limit is reached: explicit tip stretch for soft glue (`WienerHopf/SoftStretch`, proved)

* `soft_glue_stretch`: for `k/4 ≤ m w² < k`, `0 < k_p ≤ k/1000`, `r ≠ 0` there is a steady,
  admissible crack with tip stretch `r` in which **every** bond stretch (ahead, at the tip,
  in the wake) is at most `|ε| (1 + M)`, with `ε` the strain emitted behind the tip and
  `M = stretchExcess k (m w²) k_p` the explicit number
  `889 k_p/k + (13.34 q^{1/4} + 37.05 q^{1/2}) √(k/(12(k - m w²))) + 2.62 q^{1/2}`,
  `q = k_p/(k - m w²)`. `soft_glue_stretch_all`: the same for every steady crack
  (uniqueness).
* `biharmonic_crack_exists_explicit`: in the bilinear lattice (`k₀` below `d_on`, any `k₁`
  above), if `|r| √(k_p/(k₀ - m w²)) · F ≤ d_on` with
  `F = √(1 + radiation correction of soft_glue_resistance) · (1 + M)`, then the steady crack
  with tip stretch `r` exists, is admissible, no bond passes `d_on`, and `R` is the explicit
  harmonic resistance. This replaces the non-explicit `r₀` of `biharmonic_crack_exists`.

Meaning: `subdon_speed_limit` says such a crack needs `k_p r² < (k₀ - m w²) d_on²`; this
section says `k_p r² F² ≤ (k₀ - m w²) d_on²` is enough. So the speed limit
`c₀ √(1 - k_p r²/(k₀ d_on²))` is reached up to the factor `F` in `d_on`, and `F → 1` as
`k_p/k → 0` at fixed speed.

How sharp: `M` is an upper bound, not the true excess. It decays like `(k_p/k)^{1/4}`
(about 2.3 at `k_p = k/1000`, 0.33 at `k/10⁵`, at half the sound speed), and it grows as the
speed approaches the sound speed. The simulations give a true excess of 2 to 6 percent at
`k_p = 0.003 k`, decaying like `(k_p/k)^{1/2}`.

Proof (`VelocitySplit`, `SoftHolder`, `VelocityBound`, `VelocityIntegral`, `SoftStretch`):
the transform of the velocity profile has three poles on the real axis (the emitted strain
at `0`, the wake wave at `±ξ₁`). They are subtracted with regularisers whose inverse
transforms are explicit and bounded by the pole coefficients (`WHData.velocity_bound`); the
coefficient at `0` is exactly `k_p/(k - m w²) = |ε|` before rescaling. The remainder is
analytic across the real axis and is integrated there: near the poles with a Hölder-1/2
bound on `log` of the Wiener–Hopf factor (`lap_holder`, from the weighted `L²` norm of its
Fourier density), far away with the decay of the kernel (`RealAxisData.rem_integral_le`).

### Speed limits that do not need the bonds to stay below `d_on` (`Fracture/UniformWake`, proved)

These hold for any steady crack of the lattice, given only its far field; nothing is assumed
about the bonds between the tip and the far wake.

* `SteadyNonlinearCrack.uniform_wake_balance`: **any pair potential** `W` with continuous
  force `σ = W'`. If the chain is at rest far ahead and approaches a uniformly strained
  chain behind (`U(η) - (ε η + c₀) → 0`, `U'(η) → ε`), then
  `k_p r²/2 = σ(ε) ε - W(ε) - m w² ε²/2`: the energy of the snapped bond is the
  complementary energy of the wake minus its kinetic energy.
* `biharmonic_uniform_wake_upper`, `_lower`: for the bilinear law this is
  `(k₁ - m w²) ε²/2 + (k₀ - k₁) d_on²/2` when `ε ≥ d_on` and `(k₀ - m w²) ε²/2` when
  `ε ≤ d_on`.
* `intersonic_speed_limit`: bilinear lattice, wave-free tensile wake, crack at least as fast
  as the sound speed of the large-stretch branch (`k₁ ≤ m w²`). Then
  `k_p r² ≤ (k₀ - m w²) d_on²`, wherever the bonds cross `d_on`.
  `softening_speed_le`: with no hypothesis on the speed, the crack speed is at most
  `max(c₁, √((k₀ - k_p r²/d_on²)/m))`.
* `biharmonic_lower_wake_balance`, `lower_wake_speed_limit`: if the wake carries a wave but
  lies below `d_on` (`ε + 2|A| < d_on`), then
  `(k₀ - m w²) ε²/2 = k_p r²/2 + radiated energy` and again `k_p r² ≤ (k₀ - m w²) d_on²`,
  whatever the bonds near the tip do.

Meaning: this is the dichotomy seen in the simulations of the softening lattice. If
`c₁` is below the limit speed `c₀ √(1 - k_p r²/(k₀ d_on²))`, the speed saturates at that
limit; if `c₁` is above it, the speed can climb with the load but only up to `c₁`. Why a
crack faster than `c₁` is limited: its wake cannot carry a lattice wave on the soft branch
(no real wavenumber), and the energy available at a uniform wake strain `ε` is largest at
`ε = d_on`, where it equals `(k₀ - m w²) d_on²/2`.

Scope: the form of the wake (uniform, or one wave below `d_on`) is a hypothesis, not derived.
The next section weakens it to "nearly flat". Existence of steady cracks with bonds
beyond `d_on` is not proved (next section of limitations). For the stiffening lattice the
balance gives no upper limit below `c₁`, in line with the simulations.

### The same limits when the wake is only nearly flat (`Fracture/NearFlatWake`, proved)

In the simulations of the softening lattice above `c₁` the wake is flat up to small
oscillations (about 4% of `d_on` at saturation), and at saturation it sits at `d_on`, so
it oscillates across the kink. These theorems need neither convergence of the wake nor a
wave form. Hypothesis ("nearly flat", amplitude `δ`): behind some point every bond stretch
and the velocity `U'` stay within `δ` of a mean strain `ε`, and `U(η) - ε η` stays bounded.

* `SteadyNonlinearCrack.nearflat_wake_le`: **any pair potential that softens near `ε`**
  (on `[ε - δ, ε + δ]`: force below a line through `(ε, σ(ε))`, force Lipschitz with
  constant `Λ`, energy above its tangent at `ε`), `ε ≥ 0`. Then
  `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2 + Λ δ²`.
* `nearflat_speed_limit`: softening bilinear lattice (`0 ≤ k₁ ≤ k₀`), speed between the two
  sound speeds (`k₁ ≤ m w² ≤ k₀`), `ε ≥ 0`. Then
  `k_p r² ≤ (k₀ - m w²) d_on² + 2 k₀ δ²`, **also when the wake oscillates across `d_on`**.
  With the simulated ripple this correction is about 1% of the limit.
* `biharmonic_nearflat_wake_upper`, `_lower`: if the nearly flat wake stays on one side of
  `d_on`, the energy balance holds two-sided, with error `((m w² + 3|k|)/2) δ²`
  (`k = k₁` above, `k₀` below). `latticeFlux_nearflat` is the statement for the harmonic chain.

Why the error is second order: the terms of first order in the oscillation are the exact
derivative of a bounded function, so they cannot contribute to a flux that is constant
(mean value theorem on longer and longer windows). At the kink there is one more
first-order term, the loss of mean stress of a wake that oscillates across `d_on`; for a
softening law it has the sign that lowers the available energy, so the upper limit stands.

Scope: for a crack with bonds beyond `d_on`, "nearly flat" is still a hypothesis on the
wake, taken from the simulations, not derived from the equations. The error bound is an
inequality in one direction at the kink (no two-sided balance there).

### The wake of the soft-glue crack is nearly flat, with explicit ripple (`WienerHopf/WakeRipple`, proved)

For the harmonic chain (equivalently the bilinear lattice while no bond passes `d_on`) the
near-flat wake is a theorem, not a hypothesis. For `k_p ≤ k/400`, every speed
`k/4 ≤ m w² < k`, every steady crack:

* `soft_glue_wake_ripple`: the wave left behind has
  `(A ξ₁)² ≤ 4 C_k ε²`, `C_k = (k_p/k) · k/(12 (k - m w²)) · (k/(k - m w²) + 7.32)`.
  `|A ξ₁|` bounds the ripple of both the bond stretch and the velocity.
* `LatticeCrackSolution.nearflat`, `soft_glue_wake_nearflat`: far enough behind the tip
  every bond stretch and the velocity are within `2 √C_k |ε| + e` of the wake strain `ε`
  (any `e > 0`), and `U(η) - ε η` is bounded. These are exactly the hypotheses of
  `Fracture/NearFlatWake` with `δ = 2 √C_k |ε| + e`.
* `radiation_coeff_ge`: the radiation coefficient `2(1 - cos ξ) - ξ sin ξ` is at least
  `ξ² (k - m w²)/(4k)` on the dispersion curve.

So the ripple is of order `√(k_p/k)` times the wake strain: it comes from the exact radiated
energy `Γ((ζ₁/ξ₁)² - 1)` and its soft-glue bound. The constant is not sharp (0.21 `ε` at
`k_p = 0.003 k`, `v = 0.86 c`; the simulation gives 0.04).

### Lattice with bond viscosity: exact dissipation and the speed limit (`Fracture/ViscousLattice`, proved)

Model: every bond carries, besides the pair force, a viscous force `ν ḋ` (`d` the bond
stretch). In the steady frame the bond tension is
`T(η) = σ(U(η+1) - U(η)) - ν w (U'(η+1) - U'(η))` and
`m w² U'' = T(η) - T(η-1) - k_p U · [η > 0]` (`SteadyViscousCrack`; for `ν = 0` it is the
lattice above, `SteadyViscousCrack.inviscid`).

* `viscFlux_hasDerivAt`: the energy flux through the moving frame changes exactly by the
  viscous dissipation, `J' = ν w (U'(η) - U'(η-1))²` behind the tip.
* `SteadyViscousCrack.flux_le`, `.uniform_wake_le`: **any pair potential**, chain at rest
  ahead, uniformly strained wake: `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2`. The difference
  is the energy dissipated in the bonds.
* `viscous_intersonic_speed_limit`: bilinear lattice, `k₁ ≤ m w²`, tensile wake:
  `k_p r² ≤ (k₀ - m w²) d_on²` for every viscosity `ν ≥ 0`.

Scope: these are necessary conditions; existence is in the next section.

### The steady crack with bond viscosity exists, with a flat wake (`WienerHopf/ViscExistence`, proved)

`viscous_harmonic_crack_exists`: harmonic bonds of stiffness `k`, any speed with
`0 < m w² < k`, any bond viscosity with `ν w > 0`, any glue stiffness `0 < k_p < 36 m w²`,
any tip stretch `r`. There are `ε, c₀, C, δ > 0` and a profile `U` such that

* `U` is a `SteadyViscousCrack` (it solves the lattice equation of motion with the glue
  acting exactly ahead of the tip),
* `U(0) = -r`,
* `|U|, |U'| ≤ C e^{-δ η}` ahead of the tip,
* `|U - (ε η + c₀)|, |U' - ε| ≤ C e^{δ η}` behind the tip: the wake is uniformly strained,
  with **no wave** (in the undamped lattice the wake carries a wave of fixed amplitude),
* `k_p r²/2 ≤ (k - m w²) ε²/2`: the energy released is at least the snapping energy; the
  difference is dissipated in the bonds.

Unlike the undamped existence theorem there is no lower bound on the speed.

How it is built (all in `WienerHopf/`): `ViscKernel` (the symbol
`hV ξ = 2 (k + i ν w ξ)(1 - cos ξ) - m w² ξ²` has no real zero except the double zero at the
origin, `ViscData.hV_real_ne`; the kernel avoids the negative real axis,
`ViscData.MV_real_slit`; its logarithm is bounded on a strip, `ViscData.kernel_strip`),
`ViscFactor` (`ViscData.factorization`, `ViscWH.split_eq`), `ViscProfile`, `ViscSolution`,
`ViscSolutionEq` (`ViscWH.U1cV_hasDerivAt`: the profile solves the equation), `ViscWake`
(`ViscWH.wake`: only the double pole at the origin is crossed, so the wake is `ε η + c₀`),
`ViscProfileTransform` (`ViscWH.lap_UcV_line`), `ViscExistence` (`ViscWH.UcV_zero_ne`: the
tip displacement of the constructed profile is not zero, from the size of its transform high
in the upper half-plane; this is what lets any `r` be prescribed).

Not proved: that the bonds ahead stay below `r` (admissibility) for the viscous crack; the
constants `C, δ` are not explicit; the limit `ν → 0` is open. The crack with bonds beyond
`d_on` (bilinear lattice, small stiffness jump) is the next section. In simulations (`sim/visc_explore.py`) a
viscosity of 1% of critical leaves the crack speed unchanged, makes the wake exactly flat,
and bonds cross `d_on` exactly once.

### The steady crack with bonds beyond `d_on` exists (`WienerHopf/BilinearViscousCrack`, proved)

`bilinear_viscous_crack_exists`: bilinear bonds with large-strain stiffness `k₁ = k` and
small-strain stiffness `k₀ = k + κ` (softening), bond viscosity `ν w > 0`, speed below the
large-strain sound speed, `0 < m w² < k`, glue `0 < k_p < 36 m w²`, tip stretch `r > 0`,
onset `d_on > 0`, and a load large enough that the wake of the `k₁` chain is stretched past
the onset: `(k - m w²) d_on² < k_p r²`. Then there is `κ₀ > 0` such that for every stiffness
jump `0 ≤ κ ≤ κ₀` there are `ε, c₀, C, δ > 0, L` and a profile `U` with

* `U` is a `SteadyViscousCrack` of the bilinear lattice `biharmonic (k + κ) k d_on`,
* `U(0) = -r`, exponential decay ahead, flat wake `|U - (ε η + c₀)| ≤ C e^{δ η}` behind,
* **`ε > d_on`**: the wake is on the large-strain branch,
* every bond behind `-L` is stretched at least `d_on`, every bond ahead of `L - 1` at most
  `d_on` (in between, the bonds may cross `d_on` any number of times),
* the energy inequality of `Fracture/ViscousLattice` with the bilinear energy,
  `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2`.

This is the first existence statement here for a crack whose bonds pass `d_on`: the force law
really switches branch, at points that are not prescribed.

How it is built. The bilinear force is `k d + κ min(d, d_on)`. The part `κ Δ₂(U 1_{η>0})` is
linear and is put into the Wiener–Hopf kernel (`ViscMixed`: the mixed kernel is factorized
perturbatively, uniformly in `κ`, `ViscWH.exists_mix`). What is left, `corrF`
(`BilinearForcing`), vanishes wherever both neighbouring bonds are beyond `d_on` behind the
tip or below it ahead, so for the true solution it is supported in a finite window, and it
is Lipschitz with constant `8 κ` in the sup norm. The forced mixed chain is solved explicitly
(`ViscSolver`, `ViscW`, `ViscWT`, `ViscLine`, `ViscForcedEq`, `ViscForcedBounds`: kernel
solution of `b(W'' - W) = f` plus a Wiener–Hopf remainder, with bounds linear in `sup |f|`
and constants independent of `κ ≤ 1`). `BilinearFixedPoint` (`MixSolver.crack`) then finds
the profile on the window by the contraction principle (Mathlib's `ContractingWith`), with
the correction cut off outside the window; the margins of the reference solution show
afterwards that the cut-off changes nothing. The reference is the `κ = 0` crack: its wake
strain is positive (`MixWH.homN_zero_neg`, from the factorization being real at the origin)
and at least `r √(k_p/(k - m w²))` (`MixSolver.ref_wake`, from the Stage 1 energy
inequality), hence beyond `d_on` under the load condition. `hom_dev` bounds the `O(κ)`
change of all bond stretches of the homogeneous solution, and `visc_assembly`
(`ViscAssembly`) turns the complex linear solution into a real solution of the bilinear
lattice.

Limits of this theorem (not proved):

* The regime is `m w² < k₁ ≤ k₀`: the crack is slower than both sound speeds. The
  intersonic case `k₁ < m w² < k₀`, where the speed limit of `Fracture/UniformWake` and
  `viscous_intersonic_speed_limit` applies, is **not** covered (there the jump cannot be
  small), and neither is a stiffening law (`κ < 0`).
* `κ₀` is not explicit. It depends on the viscosity (the solver constants grow as `ν → 0`),
  so the statement is "stiffness jump small compared with what the viscosity allows". The
  limit `ν → 0` is open.
* Admissibility (glue bonds ahead below `r`) is not proved for this crack, and uniqueness
  is not proved.

### Supersonic crack at saturation: tip solution without wake waves (`WienerHopf/SuperKernel` to `SuperFredholm`; conditional in general)

This is the supersonic case of the book (Sect. 6.4, softening by 75%, `k_p/k = 0.1`,
`r_on = 1.124`) when the load is high enough that the wake no longer stays below `d_on`.
**What the simulation shows** (`sim/sat_book.py`, `sim/sat_book2.py`; evidence, not proof): without
any damping during fracture the speed is Mach 1.866881 with respect to the soft sound speed,
the same to seven digits when the load is tripled; the wake is flat at `1.0667 d_on` (ripple
`0.0008 d_on`); the bonds cross `d_on` exactly once, three bonds behind the tip.

**What is proved so far** (no `sorry`, no added axioms), for `0 < k₁ < m w² < k`:

* `KernelData.super_factorization`, `KernelData.exists_supWH`: the kernel of the supersonic
  tip problem (stiff glued chain ahead, soft chain behind) is positive on the real axis,
  tends to 1 and factorizes on a strip. The soft symbol has no real zero except the double
  zero at the origin: behind the tip no wave can follow the crack.
* `SupWH.sol_eq`, `SupWH.supP_bdd`, `SupWH.supN_bdd`: an explicit linear solver for the forced
  tip problem `g_k P + q_{k₁} N = F`, with bounds linear in the forcing. The two real roots
  of the glued chain are removed by a linear interpolant. For `F = 0` the solution is zero:
  there is **no free tip solution** in this regime, unlike below the soft sound speed. This
  is the mathematical form of the load-independent tip state seen in the simulation.
* `SupWH.pair`, `SupWH.wake`: the solution is a pair of the soft chain with zero viscosity,
  so the profile behind the tip is a straight line up to an exponentially small error.
  (For this the viscous pair theory was generalised from `ν > 0` to `ν ≥ 0`.)

* `SupWH.supP_sub`, `SupWH.supN_sub`, `SupWH.tipSolver`, `TipSolver.Y1c_hasDerivAt`
  (`WienerHopf/SuperLinear`, `GenForcedEq`, `SuperForced`, `GenForcedBounds`, `SuperBounds`): the solver is linear, and for a
  bounded compactly supported force `f` the function `Y = W + Z` built from it solves
  `m w² Y'' = k₁ Δ₂Y - k_p Y₊ + (k - k₁) Δ₂Y₊ + f` (soft chain behind, stiff glued chain
  ahead of the tip) off a finite set. The real-space theory is now stated once for an
  abstract tip solver (`TipSolver`), of which the supersonic solver is an instance.

* `supersonic_crack_of_self_consistent_force` (`WienerHopf/SuperCrack`): **conditional**
  existence. If a bounded, compactly supported force `f` reproduces itself, that is
  `f = corrF (k - k₁) d_on (Re Y_f)` (the force that the bilinear law adds to the reference
  problem "soft behind the tip, stiff ahead" when the bonds of `Y_f` are evaluated with the
  true law), then `Re Y_f` is a steady crack of the undamped biharmonic chain
  `biharmonic k k₁ d_on` at the speed `w`, `k₁ < m w² < k`. The existence of such an `f` is
  a hypothesis here; it is exactly the open part below.

* `supersonic_crack_of_linear_force`, `corrF_eq_linF` (`WienerHopf/SuperLinF`): fix the bond
  `ηs ≤ -1` where the strain crosses `d_on`. If the bonds from `ηs` on are below `d_on` and
  the bonds behind are beyond it, the correction force is affine in the profile (`linF`),
  supported in `[ηs, 1]`, and sees the profile only on the window `[ηs - 1, 2]`.
* `winT_compact`, `exists_linear_force` (`WienerHopf/SuperFredholm`): self-consistency is a
  linear equation `u - T u = w` on the continuous functions on the window. `T` is compact
  (Arzelà–Ascoli; the forced solution has a bounded derivative), and Mathlib's Fredholm
  alternative gives: **if the linear problem without offset (`d = 0`) has only the zero
  solution, then for every `d_on` there is a self-consistent force.** No smallness of the
  75% stiffness jump is needed.
* `supersonic_crack_of_uniqueness_and_signs`: under that uniqueness hypothesis there is a
  force `f` with `f = linF (k - k₁) d_on ηs (Re Y_f)`, and if the bond strains of `Re Y_f`
  are `≤ d_on` from `ηs` on and `≥ d_on` behind, then `Re Y_f` is a steady undamped crack of
  `biharmonic k k₁ d_on` with `k₁ < m w² < k`.

  The crossing bond may be anywhere behind the tip (`ηs ≤ 0`), so the statement covers
  the whole supersonic branch of the table below (`ηs` from `-0.5` at Mach 1.03 to `-4.5`
  at Mach 1.97).

* `linear_force_unique`: under the same uniqueness hypothesis the self-consistent force,
  and with it the profile, is determined by the speed, the crossing bond and `d_on` alone.
  The load does not enter: this is the saturation seen in the simulation.

* `supersonic_crack_wake` (`WienerHopf/SuperWake`): under the same two conditions (a linear
  self-consistent force and the sign pattern) the crack decays ahead of the tip, its wake is
  flat with a strain `ε ≥ d_on`, and the energy balance fixes that strain:
  `k_p r² = (k - k₁) d_on² - (m w² - k₁) ε²` with `r = -U 0`. At the book's parameters
  (`r/d_on = 0.65`, Mach 1.867) this gives `ε = 1.067 d_on`, the value of the simulation.

**Existence without hypotheses is now proved for one parameter set**, by a different,
computer-assisted route (next section, `supersonic_crack_exists`). The two hypotheses of
`supersonic_crack_of_uniqueness_and_signs` are not used there. In the generality of this
section (all `0 < k₁ < m w² < k`, all crossing bonds) the first is now proved and the
second remains open:

1. *Uniqueness of the linear two-switch problem* (glue ends at the tip, stiffness switches at
   `ηs`, no offset): **proved**, `FixedSol.eq_zero` (`Fracture/EnergyUnique`) and
   `SupWH.linear_unique` (`WienerHopf/SuperUnique`), for every `k₁ < k`, every `k_p > 0`,
   every crossing bond and every speed with `k₁ < m w²`. No smallness and no kernel bound
   enters. The proof: the energy balance of such a solution reads
   `(m w² - k₁) ε² + (k - k₁) e(ηs)² + k_p U(0)² = 0` (`FixedSol.energy_eq`; wake, softening
   bond and glue are three sinks of one sign), so the wake strain, the strain at the
   crossing and the tip displacement vanish. Then the acceleration has no jump, so the
   derivative of the solution is again a solution of the same problem
   (`FixedSol.deriv_sol`) and the balance applies to it, and so on: every derivative
   vanishes at the tip. Since `U'' = (lattice operator) U / (m w²)`, the even derivatives
   are bounded by `Mⁿ sup |U|`, and Taylor's formula gives `U ≡ 0`.
   Consequence, `supersonic_crack_of_signs`: for every crossing bond `ηs ≤ 0` and every
   `d_on` the linear problem has exactly one solution, and it is a steady supersonic crack
   as soon as its bond strains have the sign pattern.
2. *The sign pattern of the bond strains* of the resulting profile (open in this generality;
   this is the target of the analytic proof over a speed range). First tools for it:
   `lap_symbol_forcedOff` (`WienerHopf/Forced`) and `ForcedCrack.wienerHopf_equation`
   (`WienerHopf/ForcedCrack`), the Wiener–Hopf equation of the stiff crack with the
   softening written as a force behind the tip. Two exact balances that hold for *every*
   crossing bond, also when the strain there is not `d_on` (`AffSol.energy_eq`,
   `AffSol.momentum_eq` in `Fracture/EnergyAffine`; for the solution of the theorem
   `SupWH.balances` in `WienerHopf/SuperBalance`): energy,
   `(m w² - k₁) ε² + (k - k₁) (e(ηs) - d_on)² + k_p U(0)² = (k - k₁) d_on²`, and momentum,
   `(m w² - k₁) ε = (k - k₁) d_on + k_p ∫₀^∞ U`. Together with the tip relation between
   `∫₀^∞ U` and `U(0)` they confine the pair (tip stretch, strain at the crossing) to an
   ellipse whose leftmost point is the crack. Further tools, all proved:
   `hC_ne_zero_strip` and `hC_line3_lower` (`WienerHopf/SymbolStrip`): for
   `0.81 k ≤ m w² < k` the chain symbol `2k(1 - cos ξ) - m w² ξ²` has no zero with
   `0 < |Im ξ| ≤ 3`, and `|symbol| ≥ k (6 + 0.28 x²)` on the line `Im ξ = 3`;
   `WHData.wake_line3` (`WienerHopf/WakeExplicit`): behind the tip the harmonic tip profile
   equals a straight line plus one wave plus a remainder given by an integral on `Im ξ = 3`
   (so of size `e^{3η}`), with the same statement for its slope;
   `ForcedSol.energy_eq` and `AffSol.crossing_close` (`Fracture/EnergyForced`): the energy
   balance with a force, and from it `(e_a(a) - e_c(a))² ≤ 4 N M (c - a)` for the solutions
   with crossing bonds `a ≤ c` (`M` bounds the slope difference on `[a, c + 1]`, `N` the
   distance of the strain of the second solution from `d_on` on `[a, c]`). This is the
   continuity in the crossing position needed for an intermediate-value argument.
   For glue stiffness `k/10` the wake of the tip profile has explicit constants
   (`SupKData.wake_explicit` in `WienerHopf/SupWake`: remainder at most
   `(k_p/k) β e^{0.158} / (2.592 (3 + β)) · e^{3η}`). The solution of the linear problem with
   crossing bond `ηs ≤ -1` is a crack of the stiff chain with a force behind the tip, the
   deficit of the soft bonds (`AffSol.forcedCrack` in `WienerHopf/AffForced`). For the stiff
   chain with a force there is now a linear solver on the transform side
   (`WienerHopf/QSolver`, `UndData`: `QWH.sol_eq`, `WHData.qwh`), its profile in real space
   with equation of motion and decay ahead (`WHData.lowPair` in `UndLow`, through
   `UndPair`), and the wake of that profile: straight line plus one wave of wavenumber `ξ₁`
   plus an exponentially small remainder (`WHData.und_wake` in `UndWake`). The deficit force
   decays exponentially behind the tip; its transform is of the class the solver accepts
   and the force is recovered from it in real space (`StepForce.fclass`,
   `StepForce.LamG_eq` in `WienerHopf/ForceTransform`). With this, the solution of the
   linear problem for every crossing bond `ηs ≤ -1` is proved to be a multiple of the
   harmonic crack of the stiff chain plus the response of the stiff chain to the deficit
   force (`AffSol.stiff_split` in `WienerHopf/StiffSplit`, by uniqueness of the steady
   crack; `SupWH.stiff_split` in `WienerHopf/SupSplit` for the constructed solution).
   Right of the force the part of the response that belongs to the free stiff chain is
   evanescent with an explicit constant (`StepForce.FhC_shift`, `StepForce.FhC_line3` in
   `WienerHopf/ForceRight`: at most `M (1/γ + 1) / (2.592 k) · e^{-3 (η - ηs - 1)}`; `StepForce.sfF_lower_decay`:
   the transform of the force decays like `1/|ξ|` along lines below the real axis).
   A first tool for the tip part: a transform with one simple pole at `-i` below the real
   axis splits exactly into the pole term `c e^{-s}/2` and its inversion on the line
   `Im ξ = -3` (`lamF_pole_split` in `WienerHopf/PoleSplit`).
   Applied to the solver (`WienerHopf/GqaSplit`, `WienerHopf/TipPart`): the plus function
   of the forced solution is an exact multiple of the transform of the harmonic crack plus
   the same divided differences of a rest `A₃` (`WHData.gqP_split`), with
   `‖A₃(ξ)‖ ≤ N (1 + (1 + ξ₁²)/8) e^B / (2.592 k (Im ξ + 3))` (`WHData.gqA_rest_le`), where
   `N` bounds `|ξ| |F(ξ)|` in the band `-3 ≤ Im ξ ≤ 0` (it carries the factor
   `e^{3 (ηs + 1)}` of a force that ends at `ηs + 1 ≤ 0`).
   Behind the tip the response to any bounded plus function is line plus wave with explicit
   coefficients plus an integral at height `3` of size `kp C₃/(2.592 k) e^{3η}`
   (`wake_shift3`, `WHData.wakeQ`, `WHData.PhiQ_line3` in `WienerHopf/WakeShift3`, `WakeQ`);
   divided differences of a Laplace transform are Laplace transforms of a tail function
   (`dslope_lap` in `WienerHopf/LapSlope`).
   A comparison principle for the strain slope (`window_monotone` in
   `Fracture/WindowMonotone`): the bonds form a truss with moving masses, and on the softened
   region plus one stiff spacing the slope is a positive average with total weight at most
   `(3k/4 + k₁/4)/(m w²)`; if that is below one and the slope has one sign on the next
   spacing, the strain is monotone everywhere behind the switch bond.
   Applied to the problem with crossing bond `ηs ≤ -2` (`Fracture/AffMonotone`):
   `AffSol.strain_monotone`, `AffSol.pattern_of_root` (crossing strain exactly `d` and
   non-increasing strain on `[ηs + 1, ηs + 2]` give strain at least `d` on every bond behind
   and at most `d` on the first stiff spacing) and `AffSol.crossing_above` (if the bond one
   spacing ahead of the crossing bond is above `d`, so is the crossing bond).
   The slope hypothesis is reduced to a bound on values (`Fracture/StiffSlope`,
   `AffSol.stiff_slope`): on `[ηs + 1, ηs + 2]` the strain slope of the solution differs from
   that of a multiple `c H` of a stiff-chain solution by at most `(4k + kp) δ / b`, where `δ`
   bounds `|U - c H|` on `[ηs, ηs + 4]`. `WienerHopf/LowShift` gives the evanescent bound for
   the derivative of the free response right of the force (`StepForce.FhC1_line3`) and a
   sharp bound for the response itself (`StepForce.FhC_line3_sharp`: the window force enters
   with weight `1/3`, the wake force with `e⁻³/3`).
   `Fracture/WindowBack` gives the strain of the switch bond exactly from the window equation
   read backwards (`AffSol.crossing_strain`):
   `e(ηs) = U'(ηs + 1) - (1/b) ∫ (s - ηs) (k e(s) - k₁ e(s - 1) - (k - k₁) d) ds`.
   The tip part of the force response is a convolution (`WienerHopf/TipRest`, `ConvRep`,
   `GqaSharp`, `TipConv`): the rest of the plus function is a Laplace transform (`dP_lap`),
   a Laplace multiplier acts as a convolution (`invT_lap_mul`, by Fubini), and so
   `WHData.response_tip`: forced response = free response `F/hC` + a multiple of the harmonic
   crack + `(i/cN) ∫₀^∞ tipS(s) · (harmonic crack)'(η - s) ds`, with the last term bounded for
   every `η`, ahead of the tip too, by `‖tipS‖₁/‖cN‖` times the largest slope of the harmonic
   crack (`WHData.response_tip_le`). `UcFMono` shows that the harmonic profile does not depend
   on the line of its inverse transform, and `TipResponse` states the result for the forced
   tip solution itself (`WHData.UcG_tip`). `AffForceSize` gives the size of the actual deficit
   force on the lower line (jump `(k - k₁)(e(ηs) - d)` and strain slopes), and `UcFReal` shows
   that the harmonic crack profile of the glue `k/10` data is real-valued
   (`SupKData.UcF_im`, from the reflection symmetry `SupKData.LpS_symm` of the plus factor).
   `AffTip` puts these together for a solution with crossing bond `ηs ≤ -1`
   (`AffSol.tip_split`): `U = c · Re UcF + Re(cTip · UcF)` + free response of the deficit force
   + convolution term, with `affFree_le` (free response right of the window, decaying like
   `e^{-3(η - ηs - 1)}`) and `affConv_le` (convolution term, every `η`).
   Explicit constants of the harmonic crack itself: `AheadBound` (the profile ahead of the tip
   is largest at the tip, `WHData.re_UcF_ahead_le`; the tip value from the exact resistance,
   `WHData.tip_value_sq`; the slope ahead of the tip, `WHData.U1cF_ahead_le`), `HarmWave`
   (the wave behind the tip with coefficients `k_p U⁺(±ξ₁)/(2bξ₁ - 2k sin ξ₁)`,
   `SupKData.wake_wave`) and `HarmSlope` (real form of the slope, `SupKData.slope_real`;
   `U⁺(ξ₁) = iβ/(ξ₁ + iβ)` up to 18.3%, `SupKData.Up_xi_close`; strain slope of a bond behind
   the tip, `SupKData.strain_slope_model`). `WaveAmp` gives the wave coefficient exactly in
   modulus, `|U⁺(ξ₁)|² · 2(k-b)ζ₁²ξ₁ = (2bξ₁ - 2k sin ξ₁)(ζ₁² - ξ₁²)` (`SupKData.Up_xi_normSq`,
   from `plus_re`: the plus part of a real even function has real part `ℓ/2` on the real
   axis), and its phase up to `0.079` (`SupKData.Up_xi_polar`). `SupTip`
   (`SupWH.tip_split`) writes the constructed solution of the linear problem in the form of
   `AffSol.tip_split`, and `AffClose` (`aff_right_close`) bounds its distance to one real
   multiple of the harmonic crack right of the window. Checks against the solver:
   `sim/hslope.py`, `sim/hwave.py`.
   `Fracture/WindowOsc` (`osc_back`, `AffSol.crossing_osc`, `AffSol.crossing_osc_cmp`) reads the
   window between the switch bond and the next atom as one oscillator of frequency `√(k/b)`:
   the displacement at the switch bond is given exactly by the data one spacing ahead and an
   integral with the positive kernel `sin(ω(s - ηs))` over the stiff bond ahead, the softened
   bond behind and the reference strain (float checks in `sim/above2.py`, `sim/above3.py`).
   `Fracture/StiffGreen`, `WindowMoment`, `WindowCompanion`, `WindowElim`
   (`green_interval`, `stiff_green`, `AffSol.window_moment`, `AffSol.window_pair`,
   `AffSol.window_elim`) give a second exact relation on the window: two test functions right
   of the window and their explicit window companions tie value and slope of the difference
   at the right end of the window to the drive; eliminating the slope leaves one relation
   between the multiple of the harmonic crack (the tip stretch) and the wake strain behind the
   switch bond (float checks in `sim/l3.py`, `sim/l3p.py`). `GreenRemBound` and `TipMultiple`
   turn it into inequalities: positivity of the window kernel (`osc_nonneg`), the remainder of
   a cubic test function (`greenRem_cubic`, `greenRem_abs_le`), the matched one-function form
   (`AffSol.window_single`) and a two-sided bound of the multiple from one-sided bounds of
   the wake strain (`AffSol.multiple_bounds`).
   `Fracture/StrainTent` (`tent_hasDerivAt`, `AffSol.strain_tent`, `AffSol.strain_tent_m`)
   integrates the slope formula from far behind: behind the tip the strain times `m w²` is the
   tent average of the bond forces plus `k_p ∫₀^∞ U` (float check `sim/wakeform.py`).
   `Fracture/WakeBound` turns this into one-sided bounds: a tent average centred behind the
   switch bond puts at most half of its weight on the window (`tent_ge_split`,
   `tent_le_split`), so the wake strain is bounded above and below by the window force
   through a contraction with factor `k₁ / (m w²) < 1` (`wake_upper`, `wake_lower`,
   `AffSol.wake_strain_le`, `AffSol.wake_strain_ge`).
   `Fracture/WakeEnergy` states them with the far-wake strain `ε` alone
   (`AffSol.wake_strain_le_eps`, `AffSol.wake_strain_ge_eps`); the energy balance gives `ε²`
   from the tip stretch and the strain of the switch bond (`AffSol.eps_sq`), and
   `AffSol.eps_ge` selects the positive root, so the integral of the profile ahead of the tip
   is not needed (float check `sim/bootstrap4.py`).
   `WienerHopf/StrainWave` (`SupKData.wake_real`, `SupKData.strain_wave`) writes the harmonic
   crack behind the tip in real form, a line plus one sine wave of amplitude
   `2 k_p |U⁺(ξ₁)| / D` and phase `arg U⁺(ξ₁)`, so that the strain of a bond behind the tip
   depends on its position only through the phase of the wave.
   `Fracture/WindowStrain` gives the difference to the harmonic crack at every point of the
   window (`osc_back_gen`, `AffSol.window_osc`) and, with the slope at the right end
   eliminated by a test function, in terms of the value at the right end, the drive on the
   window and the remainder right of it (`AffSol.window_strain`). `Fracture/CubicTest` supplies
   the concrete cubic test functions `(1 - y/L)² (α + β y)` with their explicit window
   companions (`cubT`, `cubT_second_diff`, `AffSol.window_strain_cubic`,
   `AffSol.window_single_cubic`). `Fracture/BoundSystem` collects the inequalities the
   bound system is made of: two-sided bounds of the drive integrals against a non-negative
   kernel (`winDrive_integral_bounds`), the exact strain of the switch bond with the value
   at the right end of the window kept with its sign (`AffSol.crossing_strain_cubic`), and
   the size of the remainder right of the window under a weighted bound
   (`greenRem_cubic_abs_le`). `Fracture/WindowDirichlet` bounds the strain of every window
   bond without any explicit integral over the window: there the strain obeys
   `b e'' + 2k e = k e(s+1) + k₁ e(s-1) + (k - k₁) d` (`AffSol.strain_second`), an oscillator
   whose Dirichlet problem on the unit interval has a one-signed Green function
   (`dirichlet_osc`, `dirichlet_osc_le`, `dirichlet_osc_ge`), so the strain lies between
   vertex values built from the strain of the switch bond, the strain of the bond at the
   right end of the window and the range of the drive (`AffSol.window_dirichlet_le`,
   `AffSol.window_strain_le`, `AffSol.window_strain_ge`; float check `sim/spec_bvp.py`).
   `WienerHopf/TipDeep` and `AffDeepTip` put the tip part of the force response on the line
   `Im ξ = -7/2` as well: the function carrying it is bounded there with the piecewise symbol
   bound (`WHData.scaled_invT35`, `StepForce.sfF_line35_decay_sharp`, `affForce_line35`,
   `affConv_le35`), and `aff_right_close35c` states the closeness to the harmonic crack right
   of the window with both rests on the deeper line; the convolution rest is about six times
   smaller than in `aff_right_close35` (float check with every rest term at its Lean
   constant: `sim/spec_conv.py`, margins about 5 percent at both trial positions for
   `w/c = 0.975`).
   `Fracture/RestInputs` supplies the inputs of that statement from the strain ranges of the
   wake and of the window (`AffSol.strain_slope_abs_le`, `AffSol.wake_slope_abs_le`,
   `AffSol.rest_inputs`), and `WienerHopf/SlopeAhead` bounds the slope of the harmonic crack
   ahead of the tip uniformly in the position (`WHData.U1cF_ahead_uniform`).
   `WienerHopf/SlopeUniform` combines this with the explicit wake form into one slope constant
   valid at every position (`SupKData.slope_back_le`, `SupKData.slope_uniform`) and bounds the
   normalization constant from below (`WHData.norm_cN_ge`).
   `Fracture/MomentumLocal` and `WienerHopf/HarmMomentum` give the momentum balance in local
   form: the momentum flux through any point right of the crossing bond and of the tip equals
   `(b - k₁) ε - (k - k₁) d` (`AffSol.momentum_local`), the flux of the harmonic crack is `k_p`
   (`stiff_momFlux_const`, `LatticeCrackSolution.momFlux_eq`, `WHData.momFlux_harm`), and so
   the far strain `ε` is fixed by the multiple of the harmonic crack up to a functional of the
   rest on `[-1, 2]` only (`AffSol.momentum_rest`).  This fixes the sign of `ε`, which the
   energy ellipse cannot; the float iteration started from the a-priori box alone
   (`sim/spec6.py`, `EPS=2`) converges only with this relation.
   `Fracture/RestBound` packages the rest right of the window as a decaying part plus a uniform
   part, both linear in the strain ranges (`restFree`, `restConv`, `AffSol.rest_bound`), and
   `Fracture/Closure` replaces an unknown finite a-priori bound by the fixed point of a
   contraction (`affine_closure`).
   `Fracture/CrossingBounds` turns the two exact window relations into two-sided bounds of
   the strain of the switch bond and of the tip multiple, with the rest entering through a
   weight (`greenW`, `AffSol.crossing_bounds`, `AffSol.multiple_bounds_wt`); every coefficient
   is an integral of explicit functions.
   `Fracture/WindowBounds` does the same for the strain on the window
   (`strain_right_close`, `AffSol.window_le_wt`, `AffSol.window_ge_wt`).  Float check of the
   whole system with independent worst-case coefficients over a speed interval, trial positions
   at fixed wave phase, unknown multiple normalized by the drift (`sim/spec7.py`): closes for
   `w/c` in `[0.974, 0.976]` with margins of 3.6 percent at both trial positions, and still for
   `[0.973, 0.977]` (2 percent); not yet a theorem.
   Numeric phase, started: `Analytic/RootBounds` (Taylor bounds `cos_le_octic`,
   `sin_le_nonic`; location of the roots by the sign of the dispersion function,
   `KernelData.xi_gt/_lt`, `zeta_gt/_lt`) and `Analytic/Piece975` (for
   `0.974 ≤ w/c ≤ 0.976`: `0.7616 < ξ₁ < 0.7932`, `1.2082 < ζ₁ < 1.2222`).
   `Analytic/WaveForm`: the strain of the harmonic crack behind the tip as drift times
   `1 - ρ cos(χ - ξ₁(s + 1/2))` (`SupKData.strain_wave_cos`) with the exact relative amplitude
   `ρ² k (2bξ₁ - 2k sin ξ₁) ζ₁² = 2bξ₁ (k - b)(ζ₁² - ξ₁²)` (`SupKData.waveRho_sq`).
   `Analytic/Rho975`: with the dispersion relation the amplitude formula has no small
   difference of parameters left (`SupKData.waveRho_sq_xi`); on `0.974 ≤ w/c ≤ 0.976`:
   `0.7415 ≤ ρ ≤ 0.7718` (`Piece975.rho_bounds`) and tip value between `0.4286` and `0.4715`
   times the drift (`Piece975.tip_bounds`).
   `Analytic/Freq975`: the window frequencies `ω² = k/b`, `ν² = 2k/b` with their sines and
   cosines to three digits and the window constant `0.3373` (`Piece975.omega_bounds`,
   `Piece975.nu_bounds`).
   `Analytic/WaveIntegrals`: two integrations by parts against the wave `cos(θ - ξt)`
   (`cos_ibp`, `cos_ibp4`); closed forms with the factor `ω² - ξ²` for the window companion
   (`compV_cos`) and the oscillator kernel (`sin_cos_wave`).
   `Analytic/WaveKernel`: a kernel on a bond behind the tip against the strain of the
   harmonic crack is the drift times `∫K - ρ∫K cos(χ - ξ₁(t - 1/2))` up to the evanescent
   rest (`SupKData.kernel_strain_wave`); mass of the companion (`compV_integral`,
   `cubT_shift_integral`).
   `Analytic/Lipschitz`: dependence on the parameters, for evaluation at reference values:
   the wave integral is Lipschitz in phase and wave number (`wave_lipschitz`), a driven
   oscillator at rest is bounded by the response to a constant drive (`osc_abs_le`), and the
   window companion and its slope are Lipschitz in the frequency (`compV_lipschitz`,
   `osc_deriv_abs_le`, `compV1_lipschitz`).  Float check of the
   closed forms: `sim/spec9.py`; sensitivity of the bound system to each coefficient:
   `sim/spec8.py` (only four coefficients need tight enclosures).
   `Analytic/Phase`: the phase of the wave is `arctan(ξ₁/β)` up to `0.079`
   (`SupKData.waveChi_eq`), which locates trial positions defined by the phase.
   `Analytic/Beta975`: Taylor bounds of `sinh`, `cosh` on `[0, 1]`, monotonicity of the
   dispersion function ahead of the tip (`glue_disp_strictMono`), and on
   `0.974 ≤ w/c ≤ 0.976`: `0.90 < β < 0.921` (`Piece975.beta_bounds`), phase of the wave in
   `(0.611, 0.802)` (`Piece975.chi_bounds`).
   `Analytic/WindowWave`: in window coordinates the wave integral and the mass of the
   companion of a cubic and the wave integral of the oscillator kernel are explicit in the
   sines and cosines of the phase, the wave number and the frequency
   (`window_wave_integral`, `window_mass`, `window_sin_wave`).
   `Analytic/Taylor12` (Taylor bounds of cosine and sine to degree 13), `Analytic/RefTools`
   (`compV_end`, `compV1_end`, `mul_enclosure`) and the generated `Analytic/Ref975`
   (`sim/gen/gen_ref.py`): reference values of the piece around `w/c = 0.975` (sines and
   cosines at the reference points to `1e-7`, end values of the two basis companions, their
   masses, and the wave integrals of the companions and of the oscillator kernel at the two
   trial phases `π + 0.5973`, `π - 1.1526` to `5e-6`).  `Analytic/Transfer` carries these reference values to the true parameters of a piece: the companion is bounded by `Ψ (t - a)² / 2` on the window (`compV_sq_bound`), and it and its slope at the window end change by at most a multiple of `|ω₀² - ω²|` (`compV_diff_sq`, `compV1_diff_end`).  The wave integrals and masses follow: a change of the frequency and of the wave number at fixed trial phase changes the wave integral of a companion by at most `|ω₀² - ω²| Ψ/12 + |ξ - ξ₀| Ψ/24` and that of the oscillator kernel by `|ω - ω₀|/2 + |ξ - ξ₀| ω₀/6` (`wave_transfer`, `compV_wave_transfer`, `compV_mass_transfer`, `sin_wave_transfer`, `window_sin_mass`).  `Analytic/Normal` (pure algebra) brings the crossing-strain and multiple relations to their normal form: crossing strain = multiple × wave coefficient − `d` × constant + wake term ± rests (`crossing_normal_lo`, `crossing_normal_hi`, `multiple_normal`).  `Analytic/CrossingWave` applies it to the solution: with the trial phase `ψ = χ - ξ₁(ηs + 1/2)` the crossing strain and the multiple are bounded on both sides in terms of the masses and wave integrals of the two window kernels (`SupKData.crossing_wave`, `SupKData.multiple_wave`, `SupKData.kernel_wave_phase`, `SupKData.crossing_bond_wave`).  `Analytic/Basis`: the window companion of a cubic is linear in the two parameters of the cubic and nonnegative for nonnegative parameters (`compV_cubic_lin`, `compV_cubic_nonneg`); `Analytic/Enclose`: centre and radius arithmetic for the generated enclosures (`enc_add`, `enc_mul`, `enc_inv`, …).  `WienerHopf/AheadExp`: ahead of the tip the harmonic profile is within `e^P (0.3108 + 0.0853 β)` of the single exponential `β e^P e^{-β η}`, `|P| ≤ 0.079` (`WHData.re_UcF_ahead_exp`, `SupKData.ahead_exp`, `SupKData.ahead_P`, `integral_lorentz`); this bounds the strain of the bonds that reach ahead of the tip at the lower trial position (float check `sim/spec10.py` with `AHEAD=0.43`: margin 3.3 percent).  `Analytic/BoundSys`: the bound system of a trial position as an abstract structure (`BoundSys`: crossing, multiple, window, wake, momentum, energy and rest relations between the multiple, the crossing strain, the far-wake strain and the strain ranges) with the steps of one pass as lemmas whose hypotheses are inequalities between numbers (`BoundSys.rest_box`, `cross_lo`, `cross_hi`, `mult_lo`, `mult_hi`, `win_lo`, `win_hi`, `wake_lo`, `wake_hi`, `eps_mom_lo`, `eps_ell_lo`, `eps_ell_hi`, `r_abs_le`, `u0_hi`, `u0_lo`, `phi_abs_le`) and the closure of the unknown a-priori bound by a contraction (`BoundSys.closure`).  Float emulation of the passes in exactly these forms: `sim/spec11.py` (first piece: crossing strain at least `+0.036` at the upper and at most `-0.026` at the lower trial position; the structure is not yet instantiated, so this is not yet a theorem).  The passes themselves are generated Lean proofs (`sim/gen/gen_pass.py` with the coefficient boxes `sim/gen/box975_above.json`, `box975_below.json`): `Pass975Above` and `Pass975Below` in `Analytic/` show, for any `BoundSys` with normalized parameters and coefficients in the boxes of the first speed piece (boxes still float-computed hypotheses, to be replaced by proved enclosures), that the crossing strain is at least `0.0354` at the upper trial position (contraction stage plus 32 passes) and at most `-0.0257` at the lower one (16 passes).  The structure is now instantiated for a solution of the affine problem: `SupKData.boundSys` (`Analytic/SysInstance`) proves all relations of `BoundSys` at a trial position `ηs ≤ -2` with named coefficients (`Analytic/SysCross`: `sysAh`, `sysCh`, `sysGm`, `sysEv`, rest coefficients, from `crossing_wave` and `multiple_wave` with the rest weight `F e^{-7/2 y} + dc` split into its parts; `Analytic/SysRest`: `AffSol.sys_rest` with `cFree1`, `cFree2`, `cConv1`, `cConv2n`; `Analytic/SysFields`: range predicates `wkL`, `wkU`, `wnL`, `wnU`, `restP` and the window, wake, momentum, tip and a-priori relations), and `BoundSys.normalize` (`Analytic/Normalize`) scales it to unit stiffness and unit far strain, the form of the generated passes.  Its hypotheses (decomposition of the solution, regularity and momentum flux of the harmonic crack, bounds of the harmonic strain right of the window, positivity of the denominator, the matched cubic) and the enclosures of the coefficients are still to be supplied, so the sign at the trial positions is not yet a theorem.  `Analytic/SysHarm` supplies the regularity and the momentum flux of the harmonic crack (`WHData.harm_regular`, `SupKData.boundSys_harm`), `Analytic/SysMatched` the matched cubic by linearity in the cubic's coefficients (`alphaM`, `sysN_matched`, `sMv_lin`, `sCv_lin`, `sysEv_lin`, `sRvI_lin`).  Float finding (`sim/spec10.py`, `sim/spec11.py` with `ASHIFT`): the lower trial position is known only through the wave phase, whose proved enclosure is `±0.079`; this uncertainty of `±0.1` in the position would cut the margin there to under 1 percent, so the lower end is to be treated in two cases of the phase deviation (margin about 1.5 percent each).  `Analytic/HarmWindow` gives the harmonic strain of the bonds right of the window relative to the drift: the wave form with explicit remainder behind the tip (`SupKData.harm_bond`, `harm_window_behind`, `harm_e1`) and the wake form anchored at the tip value for bonds reaching ahead of the tip (`SupKData.harm_wake_anchored`).  `Analytic/PieceGen` states the enclosures of the kernel roots, the glue exponent, the frequencies and the wave phase for a speed piece with arbitrary rational ends (`PieceB`), with rational side conditions.  `Analytic/PieceAmp` does the same for the wave amplitude, the tip value and the half-angle constant, and `sim/gen/gen_piece.py` writes the numbers of one piece (first: `Analytic/P9750`, speeds 0.9745 to 0.9755).  `Analytic/CoefTransfer` carries the window integrals from rational reference parameters to the true ones, and `sim/gen/gen_coef.py` writes the resulting enclosures of the main coefficients at a trial position (`Analytic/C9750Above`, `Analytic/C9750Below` with the reference values `Analytic/Ref9750`).  `Analytic/ExpPoly` integrates cubics against the exponential rest weight in closed form (`exp_poly_integral`) and bounds the weighted window masses (`sWvE_le`, `sWsE_le`).  `Analytic/GreenBounds` has the tools for the Green weight of a cubic (`greenW_le_of`, `greenW_cub_subadd`, `cubic_integral`, `cubic_exp_integral`).  `sim/gen/gen_green.py` writes the resulting numeric bounds of the Green weights of the two test cubics (`Analytic/Green9750`).  `Analytic/RestCoef` bounds the rest coefficients of the bound system (edge terms, Green weights, exponential window weights) by explicit numbers, and `sim/gen/gen_rest.py` writes them for a speed piece (`Analytic/R9750`).  `Analytic/RestWave` bounds the coefficients that carry the exponentially small remainder of the wake wave.  `WienerHopf/SupSharp` (`SupKData.whData_sharp`) gives the factorization of the tip kernel with an explicit bound `0.08 + mobB β` of its two logarithmic factors, so that every constant of the tip response is an explicit number.  `Analytic/ConvCoef` bounds the slope constant of the harmonic crack and the convolution constants of the rest by explicit numbers; `sim/gen/gen_conv.py` writes them for a speed piece (`Analytic/V9750`).  `Analytic/TrialEnd` locates a trial position from its wave phase; `sim/gen/gen_end.py` writes, for the trial position behind the crack, its range, the exponential weights and the strains of the harmonic crack on the bonds right of the window (`Analytic/E9750Above`).  `P9750.signAbove` (`Analytic/S9750Above`, written by `sim/gen/gen_sign.py`; passes `Analytic/Pass9750Above` from the proved coefficient box `sim/gen/pbox9750Above.json`) assembles all of this: for every speed of the piece `w/c ∈ [0.9745, 0.9755]`, at the trial position behind the crack defined by the wave phase `π + 0.5973`, the strain of the crossing bond exceeds the breaking strain by at least `0.0228 d`.  The opposite sign at the second trial position (phase `π − 641/625`, ahead of the crack) is `P9750.signBelow` (`Analytic/S9750Below`): there the strain of the crossing bond stays below the breaking strain by at least `0.0077 d`.  At this position the bonds right of the window reach ahead of the tip; their strain is bounded by `SupKData.harm_bond_ahead` (`Analytic/HarmAhead`: wake form anchored at the tip value on the left end, exponential lower bound and tip value on the right end), applied on 16 short intervals in the generated `Analytic/E9750Below` (`sim/gen/gen_endb.py`).  For the root between the two trial positions, `Fracture/RootSlope` gives the slope condition of `AffSol.pattern_of_root` from bond strains: `AffSol.slope_strain` (the strain slope right of the window is `k/b` times a difference of mean strains) and `AffSol.slope_nonpos` (a lower bound of the window strain and bonds right of the window close to a multiple of a known profile).  `Fracture/RootIVT` (`crossing_modulus`, `crossing_root`): for a family of solutions, one for every crossing position of an interval, with common bounds of the slope and of the strain near the crossing bond, the crossing strain is a continuous function of the position, and opposite signs at the two ends give a position where it equals `d`.  `Fracture/RootBounds` (`AffSol.slope_abs_le`) bounds the slope of a solution behind the tip by the bond strains.  A bound of all bond strains behind the tip that holds for every crossing position at or behind two bond lengths from the tip is proved for this piece (`P9750.strain_apriori` in `Analytic/A9750`, with the generated `Analytic/Apriori9750` and the crude bound `SupKData.harm_bond_crude`); it is the uniform bound that the continuity of the crossing strain needs.  For every crossing position the linear problem has a solution with the decomposition into harmonic crack, free response and tip average (`SupWH.family` in `WienerHopf/SupFamily`), and on this piece one of these solutions, with crossing position between the two trial positions, has crossing strain exactly `d` (`P9750.root` in `Analytic/Root9750`, by the two trial signs, the uniform strain bound and the intermediate value theorem).  The coefficients of the bound system at any wave phase are combinations of their values at two phases (`sysAh_interp`, `sysEv_interp` in `Analytic/PhaseInterp`), so the enclosures proved at the two trial positions serve every position in between.  A generator (`sim/gen/gen_endr.py`, tools in `Analytic/PhaseTools`) produces, for a sub-interval of wave phases, the range of the crossing position, the weights, the strains of the harmonic crack right of the window and the enclosures of the two phase-dependent coefficients; the first sub-interval is `Analytic/E9750R30` (`P9750.endR30`, `P9750.coefR30`).  The passes of the bound system with the crossing strain fixed at the root (`sim/gen/gen_rootpass.py`) give, on this sub-interval, the range of the multiple and of the wake and window strains (`Analytic/RootPass9750R30`, abstract form).  The slope condition follows from a pointwise comparison of each bond on two spacings with the bond one spacing ahead (`AffSol.slope_of_pointwise`), and for the window bonds this comparison is reduced to explicit inequalities (`AffSol.window_ge_next` in `Fracture/RootPoint`).  For roots whose wave phase lies in the first sub-range (2.9 to 3.1, which contains the phase of the actual crack) the slope condition is now proved (`P9750.slopeR30` in `Analytic/L9750R30.lean`, from `P9750.rootDataR30`, `SupKData.root_slope` in `Analytic/RootWave.lean` and `AffSol.slope_of_cells` in `Fracture/RootPoint.lean`): there every bond behind the root is stretched beyond the breaking stretch and the bonds of the window are not; bonds whose right end is ahead of the tip are handled by 24 cells (`SupKData.ahead_cell`).  The same statement is proved on six further phase sub-ranges (`P9750.slopeRB` to `P9750.slopeRG`), so the slope condition holds at every root whose wave phase lies between π − 0.242 and π + 0.138, and sixteen generated theorems (`P9750.exclXU1` to `exclXU9`, `exclXL1` to `exclXL7`) show that no root has a phase between π + 0.138 and π + 0.5973 or between π − 1.0256 and π − 0.766 (the bound system with the crossing strain at the breaking value is contradictory there).  The coefficient enclosures at intermediate phases come from two further reference phases (`C9750Mid`, `C9750Low`) and a centre/radius interpolation lemma (`interp_encl3`).  Sharper kernel factor (general, every speed of the glue k/10 range): the plus part of the logarithm of the reduced tip kernel is at most 0.0233 on the closed upper half plane (`SupKData.lap_le_sharp`, before 0.079) and its product with the wave number at most 0.098 on the real axis (`SupKData.mul_lap_le_sharp`, before 0.288). The proof bounds the divided differences of the reciprocal symbol through its values at the three nodes (`WienerHopf/RecipDiff`, `SupNear`), uses the signs of the two parts of the tail (`SupTailSharp`) and integrates on five zones (`SupNormsSharp`, generated by `sim/gen/gen_supsharp.py`). With them the harmonic profile ahead of the tip is known to 13 percent of its tip value instead of 43 (`SupKData.ahead_exp_sharp`) and the wave phase to ±0.0233 instead of ±0.079 (`SupKData.waveChi_eq_sharp`). For that zone the slope condition is now reduced to a free-body cut (`Fracture/SlopeCut`, `Analytic/CutProfile`, `CutWave`, `CutEnds`): the strain slope on the first stiff spacing is the force on one spacing of the chain, the wave part is in closed form and concave along the spacing, so `SupKData.cut_ends` needs only a check at the two ends plus two pointwise bounds of the profile ahead of the tip. The tip value of the harmonic crack equals exactly the coefficient of its exponential profile ahead of the tip (`SupKData.tip_exact`, `Analytic/TipExact`); with it the profile ahead of the tip stays within 0.0997 drifts below and 0.0984 drifts above its continued wave form on this piece (`P9750.devLo`, `P9750.devUp`, generated `Analytic/Dev9750` from the cell lemmas in `Analytic/DevCell`), the two inputs of the end-point check of the cut. For roots with phase between π − 0.766 and π − 0.242 bonds of the slope condition reach ahead of the tip; there the slope condition is proved by the free-body cut on seven phase sub-ranges (`P9750.cutKA` … `P9750.cutKG`, generated files `E9750K?`, `RootPass9750K?`, `D9750K?`, `K9750K?`; lemma `SupKData.root_cut` in `Analytic/RootCut`, which uses the first bond right of the window as lower bound of the window bonds and keeps the wave phases correlated; bonds reaching ahead of the tip by `SupKData.harm_bond_ahead_sharp` in `Analytic/HarmAheadSharp`), with margins of 6 to 19 percent of `d`.  The bonds further right are below `d`: between one and two spacings right of the crossing position because the strain is non-increasing there (`AffSol.mid_bonds`, `Fracture/MidBonds`), beyond that by the wave form, the bound `0.934` drifts for bonds straddling the tip (`P9750.straddle`, generated `Analytic/Str9750`) and the tip value for bonds ahead of it (`SupKData.right_bonds`, `Analytic/RightBonds`).  **The piece theorem is proved**: `P9750.crack` (`Analytic/Crack9750`; in `Main` as `supersonic_crack_exists_speed_piece`): for every `k > 0`, `d > 0` and every `m`, `w` with `0.94965025 k ≤ m w² ≤ 0.95160025 k` (speed between `0.9745` and `0.9755` of the stiff sound speed, Mach 1.949 to 1.951 with respect to the soft one) the bilinear chain with soft stiffness `k/4` and pinning springs `k/10` has a steady crack, with no hypotheses and no certificates.  The assembly takes the root with the force of the constructed solution (`P9750.rootF`, `SupWH.family'`), splits the root phase over the 30 sub-ranges (16 exclusions, 7 cuts, 7 pointwise slope ranges; `P9750.signs`, `P9750.finish`) and applies `supersonic_crack_of_linear_force`.  The second piece `0.9755 ≤ w/c ≤ 0.9765` (`P9760.crack`, `Analytic/Crack9760`) was produced entirely by the piece driver: `sim/gen/piece1.sh tag wlo whi om0 xi0` (primitive enclosures, reference values, coefficients, Green weights, rests, the two trial ends and their signs) and `sim/gen/piece2.sh tag` (a-priori bound, root files, profile ahead of the tip, straddling bonds, greedy plan of the phase sub-ranges by `plan_piece.py`, their files, and the assembly by `gen_crack.py`); 19 sub-ranges, 88 generated files.  The third piece `0.9765 ≤ w/c ≤ 0.9775` (`P9770.crack`, 24 sub-ranges) came from the same driver, and `Analytic/Range974` (written by `sim/gen/gen_union.py`) joins the three pieces: **`supersonic_crack_exists_speed_range`** (in `Main`) gives a steady crack for every speed between `0.9745` and `0.9775` of the stiff sound speed (Mach 1.949 to 1.955), with no hypotheses and no certificates.  The conclusion states the sign pattern too: there is a crossing position `ηs ≤ -2` such that every bond at or ahead of `ηs` is stretched at most `d` and every bond behind it at least `d` (this rules out the trivial solution).  **Glue admissibility** is part of the conclusion as well: `U 0 < 0` and `|U η| < -U 0` for every `η > 0` (`SupKData.glue_admissible`, `Analytic/GlueAdm`).  Near the tip (`0 ≤ η ≤ 3/10`) the displacement increases: the local momentum balance at the tip (`AffSol.glue_flux`) ties the slope of the solution to that of the harmonic crack, whose slope at the tip is negative by the explicit wave form (`SupKData.harm_slope_tip`) and whose curvature is bounded on the zone by the exponential profile ahead and the wake behind; further ahead the solution is the multiple of the harmonic crack up to the rest, and the sharp exponential profile (`SupKData.ahead_exp_sharp`) keeps it below the tip value.  Smallest margin over the three pieces: about `0.018 d` (`sim/gen/gen_glue.py` writes the piece instances).  The range was not extended further, by decision: above `0.9775` the root zone reaches phases where the pointwise slope check has no margin and roots cannot be excluded, and below `0.9745` the generator needs per-speed trial phases.  Float check of the bound system with the enclosure widths of this pipeline: `sim/spec10.py` (pieces of half-width `0.0005` in `w/c` keep margins of 3.6 percent at both trial positions; not yet a theorem).  By Markus's decision the last numeric step is done on speed pieces of width
   `0.001` as internal cases of one general proof.
   Float check of the complete
   bound system with these inequalities: `sim/bootstrap3c.py`, `sim/bootstrap2s.py` (closes
   at `w/c = 0.934`, `0.95`, `0.975` with margins of 3 to 10 percent; not yet a theorem).
   `WienerHopf/SymbolDeep` and `SymbolDeepPieces` (generated by `sim/gen/gen_symboldeep.py`)
   extend the zero-free strip of the free-chain symbol to `0 < |Im ξ| ≤ 7/2`
   (`hC_one_ne_zero_strip35`) and bound the symbol from below on the line `Im ξ = 7/2` on 21
   ranges of `|Re ξ|` and by `0.711 x²` beyond 16 (`hC35_piece0` … `hC35_piece20`,
   `hC35_tail`); this prepares an evanescent bound about 2.6 times sharper than the one on
   `Im ξ = 3` (float study `sim/hcdeep.py`, `sim/hcpiece.py`, `sim/bootstrap2.py`).
   `WienerHopf/LineDeep` (generated by `sim/gen/gen_linedeep.py`) integrates the resulting
   step majorant (`hC35_inv_le`, `m35_half`), and `WienerHopf/LowDeep` gives the evanescent
   response on the deeper line: `(1/2π) ∫ dx / |hC(x - 7i/2)| ≤ 0.1718 / k` (`lowG_line35`),
   the shift of the inversion line to `Im ξ = -7/2` (`hC_ne_zero_strip35`, `hC_far_band35`,
   `lowG_shift35`, `StepForce.FhC_shift35`) and the sharp force bound
   (`StepForce.sfF_line35_sharp`, `StepForce.FhC_line35_sharp`). `WienerHopf/AffDeep`
   (`affFree_le35`, `aff_right_close35`) restates the closeness to the harmonic crack right of
   the window with this free part: coefficient about 0.049 per unit of window force and
   decay `e^{-7/2 y}`, instead of 0.129 and `e^{-3y}`.
   Not yet proved: the bound `δ` for the constructed
   solution, the position of the switch bond, and with them the sign pattern.

The speed `w` and the crossing bond `ηs` are parameters here. In the simulation they are
selected by the load-independent tip state; the theorem does not select them.

**Numerical solution of the linear two-switch problem** (`sim/two_switch.py`,
`sim/two_switch_curve.py`; not part of the proof). The linear problem of the theorem (stiff
bonds from `ηs` on, soft bonds with the constant offset `(k - k₁) d_on` behind, glue ahead of
the tip, decay ahead, bounded strain behind) is solved on a grid in `η` (20 or 40 points per
bond); the non-decaying waves of the glued chain ahead are excluded by taking the solution
of least weighted norm. The computed profiles satisfy the energy balance
`k_p r² = (k₁ - m w²) ε² - κ e_s² + 2 κ d_on e_s` to `10⁻⁴`. For each speed the crossing
point `ηs` is then fixed by `e(ηs) = d_on`. With `k₁ = k/4`, `k_p = 0.1 k`:

| Mach (`v/c₁`) | `ηs` | `r/d_on` | wake strain `/d_on` |
|------|------|------|------|
| 1.20 | -0.64 | 2.369 | 1.310 |
| 1.40 | -0.78 | 2.020 | 1.194 |
| 1.60 | -0.99 | 1.567 | 1.137 |
| 1.70 | -1.16 | 1.281 | 1.114 |
| 1.79 | -1.42 | 0.972 | 1.091 |
| 1.867 | -1.86 | 0.656 | 1.067 |
| 1.92 | -2.53 | 0.408 | 1.045 |
| 1.95 | -3.35 | 0.258 | 1.030 |

Figure: `sim/figures/out/new_supersonic_speed_law` (`sim/figures/speedlaw.py`), speed and
wake strain against `r_on`, MD points on the curve of the linear problem from Mach 1.06 to
1.90 with no fitted parameter.

So the speed of the supersonic crack is a function of `r/d_on` alone (it tends to the stiff
sound speed, Mach 2, as `r/d_on → 0`). The time-domain runs at the book's parameters give
Mach 1.79, 1.867, 1.92 for `r/d_on = 0.963, 0.650, 0.394` (`r_on = 1.1235, 1.124, 1.125`) and
a wake at `1.0667 d_on` for the middle one, in agreement with the table. In all computed
cases the bond strain is strictly decreasing in `η`, from the wake value to zero, and crosses
`d_on` once with a slope of about `-0.18 d_on` per bond (Mach 1.867), so the sign pattern of
hypothesis 2 holds with room, and the linear problem is well conditioned (no sign of a
non-zero solution without offset, hypothesis 1). This is numerical evidence for both
hypotheses over the whole range of speeds; it is not a proof of either.

### The supersonic crack exists: computer-assisted proof (`Period/`, proved, no hypotheses)

`supersonic_crack_exists` (`Main`, proof in `Period/Supersonic`): the lattice with bilinear
softening bonds (stiffness `1` up to the stretch `d_on = 1`, then `1/4`, softening by 75%),
mass `1`, glue stiffness `k_p = 1/10` ahead of the tip, has a steady crack
`u_n(t) = U(n - w t)` at the speed **`w = 19/20`**, that is Mach 1.9 with respect to the sound
speed `1/2` of the stretched chain behind the tip. The theorem gives functions `U, U', U''`
and a point `ηs` with:

* `SteadyNonlinearCrack (biharmonic 1 (1/4) 1) 1 (1/10) (19/20) U U' U''`: Newton's equations
  with the true bilinear bond law at every point, glue acting exactly ahead of the tip;
* `-2.2118928 < ηs < -2.2118927`, the bond stretch `U(η+1) - U(η)` is `≤ d_on` for `η > ηs`
  and `≥ d_on` for `η < ηs` (one crossing; a stiff zone of 2.2 bonds behind the tip);
* `|U(η)| ≤ 250 (3/5)^⌈η⌉` (decay ahead of the tip);
* `-0.5041008 < U(0) < -0.5041006`: the glue bond of the tip atom breaks at the stretch
  `r = 0.5041007 d_on`.

These are the material parameters of the supersonic case of the book (Sect. 6.4). The speed
is prescribed and the breaking stretch of the glue is the result; `r/d_on = 0.504` at Mach
1.90 lies on the computed speed law above (between the rows Mach 1.867 and 1.92).

How it is proved (time domain, no Wiener–Hopf):

1. *Period map* (`KOp`, `Tab*`, `Flow*`, `Chain*`, `GenSpec`, `ChainThm`): in the frame of
   the tip one period `T = 1/w` of the lattice with prescribed switching (bond `-2` softens
   at the time `τ`) followed by a shift by one atom is an affine map on bounded sequences
   with the weight `(5/3)ⁿ`. Every wave of the glued chain is slower than the crack, so this
   map contracts: `‖L³²‖ ≤ 0.807` in the weighted maximum norm (`Contract32`), from integer
   tables (scale `2⁶⁴`, Taylor polynomials with remainder) multiplied and bounded inside the
   Lean kernel. Hence a unique periodic orbit for every switch time in a bracket (`Orbit`).
2. *Switch time* (`PointCert`, `Bracket`): an approximate orbit with a certified distance to
   the true one; the stretch of bond `-2` at the switch is below `d_on` at one end of a
   bracket of width `4·10⁻¹⁰` and above at the other; intermediate value theorem
   (`exists_switch_time`).
3. *Profile* (`Piecewise`, `Trajectory`, `Assemble`): `U(n - w t) := u_n(t)` is twice
   differentiable across the switch and across periods and solves the lattice equations of
   the bilinear law provided each bond is on the side of `d_on` that the switching assumed
   (`crack_of_signs`).
4. *Signs* (`SwitchPert`, `CertC0`, `LocDefs`, `CertS`, `LocSound`, `LocEncl`, `LocCert`,
   `SignWindow`, `SignsProof`): the orbit is within `10⁻¹²` of the approximate one for all
   switch times of the bracket; on 20 substeps of the period the stretches of bonds `-5` to
   `11`, the stretch rate of bond `-2` and two second differences are enclosed by Taylor
   expansion in time with integer arithmetic (`Cs_ok`); bond `-2` by monotonicity in time;
   bonds far ahead by the weight; bonds far behind by a maximum-principle estimate for the
   soft chain (`wake_strain`: the stretch behind differs from its value four bonds behind
   the tip by at most `0.014 d_on`, and that value is at least `1.03 d_on`).

Computer assistance: seven large `decide +kernel` certificates (`Cert32`, `Cert32B`, `CertM`,
`CertP`, `CertC`, `CertC0`, `CertS`), integer arithmetic evaluated by the Lean kernel. No
`native_decide`, no external solver is trusted: the approximate orbits are literals in
`V*Data`/`Cert32Data` and only checked. Each certificate takes about a minute and up to
13 GB of memory. Scripts that produced the literals: `sim/cert/`.

**Second speed: the book's `r/d_on = 0.65` point (`Range/`, `Range/P0`, proved, no
hypotheses).** `supersonic_crack_exists_r065` (in `Main`; proof `Range/P0/Point.lean`): the
same lattice has a steady crack at the speed `9341185/10^7`, Mach 1.868237 with respect to the
soft sound speed. One crossing of the onset stretch at `ηs ≈ -1.87302577`; the glue bond of
the tip atom breaks at the stretch `-U(0)` with `0.6500001 < -U(0) < 0.6500002`. This is the
supersonic point of Fig. 6.20 of the book (`r/d_on = 0.65`, Mach 1.867): the breaking stretch
is an output of the theorem, and the speed was chosen so that it comes out at 0.65. At this
speed the bond that switches during a period is the first bond behind the tip (at Mach 1.9
it is the second), so the stiff zone at the tip is a little under two lattice spacings long.
The folder `Range/` redoes the analytic part for a general period `T` (speed `1/T`) and a
general switch time: `Chain`, `Contract` (period map with the switching bond and the numbers
of substeps as parameters), `Orbit` (`Contr T τ`, `xstar T τ`), `Trajectory`, `Assemble`,
`Signs` (`Window T τ` gives all sign conditions, for `T ≤ 1.08`), `PointCert`, `SwitchPert`,
`LocCert`, `Exists` (`crack_of_bracket`: contraction on a bracket of switch times, the
strain of the switching bond on both sides of the threshold at its ends, and a certified
window give the crack), `Box` (certificates give these hypotheses). `Range/P0` holds the data
and six kernel certificates for this speed (`CertA`, `CertB`: 32 periods contract with factor
`0.8765`; `CertM`, `CertP`: switch time in `[0.9345985252, 0.9345985260]`; `CertC`: orbit
known to `3·10⁻¹²`; `CertS`: window on 20 substeps). Scripts: `sim/cert/range/`. The Mach 1.9
proof in `Period/` is unchanged.

**An interval of speeds around the `r/d_on = 0.65` point (`Range/Bm4` … `Range/Bp7`,
`Range/Interval`, proved, no hypotheses).** `supersonic_crack_exists_speed_piece` (in `Main`; proof `Analytic/Crack9750.lean`, fully
analytic, no certificates): for every `k > 0`, `d > 0` and every `m`, `w` with
`0.94965025 k ≤ m w² ≤ 0.95160025 k` (speed between `0.9745` and `0.9755` of the stiff sound
speed; Mach 1.949 to 1.951 with respect to the soft sound speed) the bilinear chain with soft
stiffness `k/4` beyond `d` and pinning springs `k/10` has a steady crack.  First piece of the
general proof over a speed range.  `supersonic_crack_exists_speed_range` (in `Main`; union `Analytic/Range974` of the pieces
`Crack9750`, `Crack9760`, `Crack9770`): the same statement for `3798601/4000000 k ≤ m w² ≤ 152881/160000 k`,
i.e. every speed between `0.9745` and `0.9775` of the stiff sound speed (Mach 1.949 to 1.955), with the crack's sign pattern (crossing position `ηs ≤ -2`, bonds at or ahead of it stretched at most `d`, bonds behind it at least `d`) and admissible glue: the tip glue spring is stretched (`U 0 < 0`) and every glue spring ahead of the tip is stretched strictly less (`|U η| < -U 0` for all `η > 0`; `SupKData.glue_admissible` in `Analytic/GlueAdm`, instances `P9750.glue`, `P9760.glue`, `P9770.glue`).  The certificate theorems (`supersonic_crack_exists`, `_r065`, `_interval`) do not state glue admissibility.
* `supersonic_crack_exists_interval` (in `Main`;
proof `Range/Interval.lean`): for EVERY speed `w` with `0.934066 ≤ w ≤ 0.934150` (Mach 1.86813
to 1.86830 with respect to the soft sound speed) the same lattice has a steady crack at the
speed `w`, with one crossing of the onset stretch at a point `ηs` with
`-1.8736 < ηs < -1.8721`, geometric decay ahead of the tip, and breaking stretch `-U(0)` of
the tip glue bond between `0.64971` and `0.65048`.
`supersonic_breaking_stretch_brackets_065`: at the speed `0.9341150` there is such a crack
with breaking stretch above `0.65002`, at the speed `0.9341220` one with breaking stretch
below `0.64998`, so the interval straddles the book's value `0.65`.
`supersonic_breaking_stretch_ends`: at the slow end of the interval there is such a crack
with breaking stretch above `0.65040`, at the fast end one with breaking stretch below
`0.64979`. The interval is the union of twelve adjacent "boxes" of periods `1/w`
(`Range/Bm4`, …, `Range/B0`, …, `Range/Bp7`; each has its own certificates and a theorem
`crack_T` for all periods of the box, with sharper bounds: `ηs` within `3·10⁻⁴` and the
breaking stretch within `8·10⁻⁵`); `Range/Interval` (`crack_of_period`) joins them. The
interval is still short (relative width `9·10⁻⁵` in the speed); more boxes can be added
side by side with the same generators (`sim/cert/range/boxall.py NAME K`, about 20 minutes of
kernel checks per box).
How a whole interval is covered: (1) `Contr T τ` is now a bound for the inverse of `1 - L`
(`Range/Orbit`); a certificate at the centre of the box (64 periods contract, `Range/Resolvent`,
kernel stages `CertQA`…`CertQD` with two checkpoint tables) is carried to all periods and
switch times of the box by a Neumann series (`Near`: `Mτ_near`, `contr_near`). (2) On each of
two lines in the plane of period and switch time, one just below and one just above the curve
where the switching bond reaches the onset stretch, four ordinary point certificates at
equally spaced nodes are interpolated by a cubic (`Cub`, `Line`: `line_sound`): the
interpolant is an approximate periodic orbit with residual `1.2·10⁻¹²` on the whole line, so
the strain of the switching bond is below the threshold on one line and above it on the
other, for every period of the box (`CertNm0`…`CertNp3`, `CertV`). (3) The sign conditions
are checked at the four node vectors with thresholds tightened by a margin, and a stability
lemma compares every orbit of the box with the nearest node trajectory at equal times
(`Stable`: `window_near`; `CertS0`…`CertS3`). (4) `BoxLine` (`box_sound`) and `BoxTip`
(`box_crack`) assemble the crack for every period of the box; `CertB` checks the rational
inequalities that link the certificates. The 18 kernel checks take about 20 minutes in
total for one box. Generators: `sim/cert/range/boxall.py` (whole pipeline for one box; parameters
of all boxes in `boxes.json`), `boxgen.py`, `boxdefs.py`, `boxcerts.py`, `boxthm.py`,
`boxunion.py`.

What this does not say: this is one parameter set, with one isolated speed (Mach 1.9) and one
short interval of speeds; for a given speed the steady crack is not shown to be unique, so the
breaking stretch is not shown to be a function of the speed (and hence not shown to equal 0.65
exactly at some speed, only to lie on both sides of it at the two ends); uniqueness of the steady crack, its stability and
its emergence from a start at rest are not proved; that the glue bonds ahead of the tip stay
below their breaking stretch `r` before the tip arrives (admissibility) is not part of the
statement; the flatness of the wake is proved to `±0.014 d_on` in the stretch, not its limit
value.

### A crack started from rest reaches a definite speed: strongly damped chain (`Atomistic/OverdampedFront`, proved)

Model (this is NOT the Newtonian chain of the rest of the library): no inertia, a drag on
every atom, the same load `F` on every atom, explicit time step `τ`:
`u_n ← u_n + τ (k (u_{n+1} - 2u_n + u_{n-1}) - k_p u_n [glued] + F)`; the glue of atom `n`
snaps for good when `u_n ≥ r`. Start at rest in the glued equilibrium `u ≡ F/k_p`, with the
atoms `n ≤ 0` already debonded.

`overdamped_front_speed`: for `k, k_p, F, τ > 0`, `τ(2k + k_p) ≤ 1` and `F/k_p < r`,
(i) every atom's glue snaps after finitely many steps (the crack never arrests), and
(ii) with `J(n)` the step at which atom `n` snaps, `J(n)/n` converges to a limit
`L ≥ 1`. So the tip reaches a definite average speed `1/(L τ)` lattice spacings per unit
time, from a start at rest, for every load.

Proof: the step preserves the order of two states (`step_mono`), displacements never
decrease (`traj_mono`), a shift comparison gives `J(n+m) ≤ J(n) + J(m)`
(`snapStep_subadd`), Fekete's lemma gives the limit, a monotone-limit argument gives
propagation (`propagates`), and locality of the step gives `J(n) ≥ n` (`le_snapStep`).

What this does not say: it is a time-stepped model, not continuous time; it is strongly
damped and uniformly loaded, not the undamped end-loaded chain of the MD; it gives the
average speed, not convergence of the profile to a travelling wave, and no formula for the
speed. For the undamped chain convergence from rest remains unproved (below).

### End to end, in atomistic parameters only (`Main`)

* `harmonic_chain_crack_speed`: a steady crack speed exists iff `γ ≤ F²/(2k)`, and then
  `v = a √(k/m) (F² - 2kγ)/(F² + 2kγ)`.
* `harmonic_chain_subsonic`: that speed is below the sound speed `a √(k/m)`.
* `biharmonic_chain_crack_speed`: the large-strain formula with `c₁ = a √(k₁/m)`.
* `biharmonic_chain_supersonic`: for `k₀ < k₁` there are loads for which the crack is
  faster than `a √(k₀/m)` (under the criterion `G = Γ`).
* `harmonic_chain_crack_speed_from_snapping`: with substrate springs `k_p` snapping at `r`
  and no energy criterion, a steady speed exists iff `k_p r²/2 ≤ F²/(2k)`, and then
  `v = a √(k/m) (F² - k k_p r²)/(F² + k k_p r²)`.
* `biharmonic_chain_resistance`: for every speed below both sound speeds there is a steady
  bonded-zone profile with the tip bond at its snapping stretch, and `G = k_p r²/(2a)`.
* `biharmonic_chain_intersonic`: for `k₀ < k₁` and every speed between the two sound
  speeds, `G = k_p r²/(2a) + D` with `D > 0`.
* `lattice_crack_resistance`: the exact resistance of the discrete harmonic lattice,
  `R/Γ = (ζ₁/ξ₁)²`, and the radiated energy (hypotheses as in the section above).
* `supersonic_crack_exists`: the bilinear softening lattice (`k₁ = k/4`, `k_p = k/10`) has a
  steady crack at Mach 1.9 with respect to the soft sound speed, with one crossing of the
  onset stretch 2.2 bonds behind the tip; no hypotheses (computer assisted, section above).
* `supersonic_crack_exists_r065`: the same lattice has a steady crack at Mach 1.868237, where
  the glue breaks at `0.65 d_on` to within `2·10⁻⁷` (the book's Fig. 6.20 point); no
  hypotheses (computer assisted).
* `supersonic_crack_exists_interval`: the same lattice has a steady crack at EVERY speed from
  Mach 1.86813 to Mach 1.86830 (speeds 0.934066 to 0.934150), with breaking stretch
  between `0.64971 d_on` and `0.65048 d_on`; `supersonic_breaking_stretch_brackets_065`: above
  `0.65002` at the speed 0.9341150, below `0.64998` at the speed 0.9341220;
  `supersonic_breaking_stretch_ends`: above `0.65040` at the slow end, below `0.64979` at the
  fast end; no hypotheses (computer assisted, twelve boxes of certificates).

### Checked against Buehler & Gao (2004), "Atomistic and continuum studies of supersonic fracture in one dimension"

**Linear case: identical.** The paper's `ε_e/ε₀ = 1/(1+α)` (eq. 12) is `tipStrain`;
`G = G₀ (1-α)/(1+α)` with `G₀ = σ₀²/(2E)` (eqs. 15, 17) is `harmonic_tipEnergyRelease`;
initiation `σ₀²/(2E) = R₀` (eq. 16) is `harmonic_initiation` / `griffith_harmonic`;
`E = k a₀`, `ρ = m/a₀`, `c₀ = √(E/ρ)` (eqs. 30, 31) are `youngsModulus`, `massDensity`,
`latticeSoundSpeed_eq_sqrt`; `R₀ = k_p r̂²/(2a₀)` (eq. 29) is `fractureEnergy` with
`γ = k_p r²/2`. The closed-form speed `v = c (G₀-Γ)/(G₀+Γ)` is the paper's eq. 17 with a
constant fracture resistance `R(α) = R₀`, which the paper calls a good approximation at
low speed and reports as holding in MD up to about 0.8 c₀.

**Substrate model (`Atomistic/Pinning`).** The paper's pinning springs `k_p` that snap at
`r̂` are formalized. `intact_iff`: all substrate bonds are intact iff
`F²/(2k) ≤ γ/λ`, where `λ ∈ (0,1)` solves `λ² - (2 + k_p/k)λ + 1 = 0`; `pinned_unique`:
the equilibrium is unique among bounded ones. So the lattice initiation load exceeds the
Griffith load by the factor `1/λ` (`griffith_le_lattice`), and `λ → 1` as `k_p/k → 0`
(`tendsto_decayFactor`). This is the convergence to the Griffith prediction for
`k_p ≪ k` reported in Table I of the paper. If the two columns of that table are read as
the Griffith prediction and the bond energy at which fracture actually started, their
ratio is 0.38, 0.77, 1.03 for `k_p/k = 1, 0.1, 0.01`; `λ` evaluates to 0.38, 0.73, 0.90.
(That reading of the table is an inference, not something stated in the paper.)

**The same model in the book** (M. J. Buehler, *Atomistic Modeling of Materials Failure*,
Springer 2008, Sect. 6.4). Equation numbers there: local strain `ε_t/ε₀ = 1/(1+α)` (6.47),
`g(α) = (1-α)/(1+α)` (6.50), initiation (6.51), `R(α)` (6.52), bilinear law (6.53), chain
energy with snapping glue (6.65), `R₀ = k_p r̂²/(2a₀)` (6.66), `E = k a₀` (6.67), biharmonic
potential with `k₀ = k`, `k₁ = (1+β)k` (6.74). The book states that viscous damping
(`η = 0.3`) is used only while the pre-strained bar is equilibrated with unbreakable glue,
and that the fracture runs are undamped; `sim/md_explore.py` follows that procedure.
Its Table 6.2 uses `k_p/k = 10, 1, 0.1, 0.01, 0.003`; the supersonic runs (Figs. 6.20, 6.21)
use `k_p/k = 0.1`, `σ₀ = 0.1`, `r̂ = 0.001`, `β = -3/4`. Re-run here with those values and
`r_on = 1.124`: the crack moves at Mach 1.87 with respect to the soft wave speed (the book
reports Mach 1.85), and the proved bound `k_p r² ≤ (k₀ - m w²) d_on²`
(`intersonic_speed_limit`) gives Mach 1.96; for `r_on = 1.1235, 1.125` the runs give Mach
1.79, 1.92 against bounds 1.91, 1.98. The bound is not attained because the glue is stiff
(`k_p = 0.1 k`): the lattice resistance exceeds `k_p r²/2`. Two differences to keep in
mind: the book's strain (6.69) is an average over two bonds, the theorems speak of single
bonds; and existence of the steady crack with bonds beyond `d_on` is proved only for a
small stiffness jump below the soft wave speed, not for the book's supersonic runs
(for those only the speed limits are proved).

**Supersonic case (`Fracture/BiharmonicSoftening`).** The paper's case is a potential
that *softens* with strain (`E_g < E_l`): soft far field, stiff zone at the tip. Proved for
the exact solution of the bilinear continuum (a single unloading shock): the shock speed
lies between the two wave speeds (`shock_speed_bounds`); mechanical energy is lost at the
rate `G v` at the tip plus a non-negative dissipation at the shock
(`shockWindowEnergy_hasDerivAt`, `shock_dissipation_nonneg`); the crack is slower than
the *local* wave speed (`softening_speed_lt`); and every speed between the far-field and
the local wave speed is attained (`exists_supersonic_softening`). These are the paper's
conclusions.

**One difference from the paper.** The paper's formula for the emitted strain in the
hyperelastic case, `ε_e = σ₀/(E_l (1+α_l))` (eq. 22), is obtained from the concept of
local elastic properties. `local_ansatz_exact_iff` proves that it satisfies the jump
conditions (continuity and momentum balance at the front) of the bilinear continuum iff
the far field is on the linear branch, `σ₀ = E_l ε₀`. In the hyperelastic case it is an
approximation, and the exact emitted strain is larger (`local_ansatz_lt_exact`); it
solves `ρ v² ε_e² = (σ₀ - E_l ε_e)(ε₀ - ε_e)` (`jump_elim`).

The earlier stiffening results (`Fracture/Biharmonic`, `Fracture/BiharmonicMixed`) are the
opposite sign of nonlinearity and are not in the paper.

## Simple MD of the chain (`sim/md1d.py`)

A short, self-contained molecular-dynamics script of the 1D model (velocity Verlet, numpy
only): harmonic or biharmonic bonds with onset `d_on`, glue that snaps irreversibly, start
from rest after a damped equilibration, optional drag (`--eta`) or bond viscosity (`--nu`).
Defaults are the parameters of Buehler & Gao (2004): `m = 1`, `k = 28.5732`, `a0 = 2^(1/6)`,
`r_break = 0.008`, `sigma0 = 0.02`, glue `k_p = 0.003 k`. It prints the crack speed in units
of the small-strain sound speed, the strain emitted behind the tip, and where and how often
bonds cross `d_on`. Example: `python3 sim/md1d.py --k1 7.1433 --eps-on 5.5e-4`.
It is an experiment tool, not part of any proof. Checks so far: harmonic chain
`v/c0 = 0.4364` against `0.4369` from the continuum balance, emitted strain ratio `0.696`
against `1/(1+α) = 0.696`; softening chain (`k1 = k/4`) runs faster than its large-strain
sound speed (`v/c0` up to `0.93` against `c1/c0 = 0.5`).

## Experiments with the simulator (`sim/md_explore.py`, not part of the proof)

Same model as `md1d.py`, with diagnostics. `python3 md_explore.py stretch|softening|regimes|rise`.
Parameters of the 2004 preprint (`m = 1`, `k = 28.5732`, `r_break = 0.008`), `k_p = 0.003 k`
unless stated.

* `stretch` (harmonic chain, `k_p/k` from 0.003 to 1, three loads each): the largest bond
  stretch near the tip and in the wake is the emitted strain times 1.02 to 1.06 for
  `k_p = 0.003 k`, growing like `√(k_p/k)` (1.2 to 1.6 for `k_p = k`). The emitted strain
  agrees with `(r/a₀)√(k_p/(k - m v²))` to 0.1 to 5 % for soft glue. The glue snaps strictly
  in order, one atom at a time, in every steady run up to `k_p = k`; the atom ahead of the
  tip is at 0.95 `r` (soft glue) down to 0.25 `r` (`k_p = k`) when the tip atom snaps.
* `softening` (`k₁ = k/4` or `k/2`): while the strain emitted by the tip is below the onset
  strain, the speed agrees with the continuum jump conditions (0.7433 against 0.7467,
  0.8084 against 0.8152, in units of `c₀`). At higher load the speed stops growing: 0.8583
  for onset strain `8·10⁻⁴` at every load tried (limit of `subdon_speed_lt`: 0.8729), 0.6133
  for `5·10⁻⁴` (limit: 0.6249). The tip-zone bonds then peak at 1.03 to 1.06 `d_on`, and the
  extra load is carried by a slower wave in the far field.
* `regimes`: the saturation occurs when the large-strain sound speed `c₁` is below the
  limit speed (`k₁ = 0.3 k`: 0.6152 at all higher loads). If `c₁` is above it (`k₁ = 0.6 k`,
  `0.9 k`, or stiffening `k₁ = 1.5 k`, `4 k`) the tip-zone bonds go far beyond `d_on` and
  the speed keeps growing with the load, approaching `c₁` (for stiffening: above `c₀`).
  That regime is not covered by any lattice theorem here.
* `rise` (undamped, from rest): the local speed is within 1 % of the steady speed after 30
  bonds for `k_p = k`, 250 for `k_p = 0.1 k`, 130 to 450 for `k_p = 0.003 k`; no persistent
  oscillation. This is evidence only; convergence for the undamped chain is not proved.

## What is NOT proved (read this before citing the result)

1. **The lattice `R(v)` is a theorem about steady solutions, which exist for speeds
   between `c/2` and `c`. What is not proved about them**, for different reasons:
   * *Existence of the steady lattice solution.* **Now proved** for `k/4 ≤ m w² < k`
     (`steady_crack_exists`, Wiener–Hopf construction formalized in full).
   * *Admissibility* (no substrate spring ahead of the tip reaches the stretch `r` before
     the tip arrives). **Proved for soft glue**: for every speed with
     `k/4 ≤ m w² < k` and every `0 < k_p ≤ k/100` the crack is admissible
     (`soft_glue_admissible_100`, `soft_glue_snapping_crack_100`,
     `soft_glue_all_admissible_100`; first proved for `k_p ≤ k/1000`, then `k/200`;
     the threshold is explicit and uniform in the speed, but not sharp).
     Also proved at `k_p = k/10` for the fast cracks `0.81 k ≤ m w² ≤ 0.98 k`
     (`glue_tenth_admissible_sign`).
     **Not proved for other `k_p > k/100`**, in particular not on the whole range `k_p ≤ k`
     where numerics show admissibility; the method used cannot cover all `k_p`, because
     the sign condition it relies on fails for `k_p/k ≥ 10` near `0.5c` (see below).
     Also proved (`Atomistic/Admissible`): if the steady
     profile is admissible, then with irreversible snapping the spring of atom `x` is
     intact exactly while `x - w t > 0`, so the travelling wave is an exact solution of
     the snapping lattice (`SteadyLatticeCrack.snapping_solution`). Numerical evidence
     (`sim/admissibility.py`, not part of the proof): for `k_p/k` from 0.1 to 100 and
     speeds from `0.5c` to `0.99c` the constructed solution satisfies
     `0 ≤ U(η)/U(0) < 1` for all `η > 0`, so it is admissible. A proof would follow from
     `Re U⁺(ξ) ≥ 0` on the real axis (the even extension of the profile ahead is then
     positive definite), which holds numerically in most of that range but not all of it
     (it fails slightly for `k_p/k ≥ 10` near `0.5c`), so this is not the route to a
     general proof. No proof exists in the literature either; there it is checked
     numerically, and it fails at low speed (next point).
     Also proved (`WienerHopf/AdmissibleFar`): every steady solution with `r ≠ 0` has
     `|U(η)| < |r|` for all `η` beyond some finite `η₀` (`admissible_far`), so
     admissibility is a condition on the bounded interval `(0, η₀]` only
     (`admissible_of_interval`). The constant `η₀` is not explicit, so this does not
     yet reduce admissibility to a finite computation.
     Numerically (`sim/kernel_monotone.py`) the kernel `K` is increasing on `(0, ∞)`
     everywhere in the range, and `K/ξ²` is decreasing for `k_p ≤ k` and
     `m w² ≥ k/2`; together these two properties would give `Re U⁺ ≥ 0` and hence
     admissibility in that regime. Neither monotonicity is proved.
     One link of that chain is now proved (`WienerHopf/PosDef`,
     `WienerHopf/AdmissibleTransform`): if the transform of the profile ahead of the tip,
     normalised by the tip value, has nonnegative and integrable real part on the real
     axis, then every spring ahead of the tip is stretched strictly less than the tip
     spring, so the crack is admissible (`abs_lt_of_re_lap_nonneg`,
     `LatticeCrackSolution.admissible_of_transform`). The hypothesis is proved for the
     constructed solution only for small `k_p` (above). For general `k_p`: The two missing links: (i) positivity of the transform
     from the two monotonicity properties (needs the real-axis boundary values of the
     Wiener–Hopf factor, which the existence proof does not expose); (ii) the
     monotonicity of `K/ξ²` itself. For (ii), the condition is that
     `Φ(t) = 2t(ζ₁²-ξ₁²)PQ + k_p h'(t)` has the sign of `(t-ξ₁)(t-ζ₁)`, and its
     normalised margin is between 0.0003 and 0.001 at `m w² = k/2` and about 0.01 at
     `m w² = 0.9k` (`sim/sign_margin.py`). With margins that small a machine-checked
     interval proof over the three variables `(ξ₁, ζ₁, t)` is out of reach of
     kernel-checked arithmetic here.
   * *Low speeds.* The several-wave formula is proved (`GenCrack.resistance`), but for
     this very chain Gorbushin & Mishuris (arXiv:1704.08222) find that the steady solutions
     below about 0.27 of the sound speed violate the snapping criterion (a bond ahead of
     the tip is stretched beyond `r` first). So the low-speed formula describes solutions
     of the linear problem that the snapping lattice does not realise.
   * *Approach to the steady state from rest.* Open in the literature (numerical
     simulations only, with other regimes such as bonds breaking in clusters). Proved here
     only for a strongly damped, uniformly loaded, time-stepped chain
     (`overdamped_front_speed`: the tip reaches a definite average speed from rest); for
     the undamped Newtonian chain it is not proved. Proved for the undamped transient
     problem: the energy balance of the snapping chain and the bound on
     the number of snapped bonds by the energy input (`Atomistic/SnappingChain`). Not
     proved: that the crack started from rest converges to the steady crack, or that the
     steady crack is stable under perturbations.
     For the continuum model the question is closed (`Fracture/FromRest`,
     `harmonic_from_rest`): the Hellan field started at rest with a uniformly strained
     free part satisfies the initial conditions, keeps the bonded part at rest, and its
     tip moves at the steady speed `v = c (G₀ - Γ)/(G₀ + Γ)` from the first instant, with
     `G(v) = Γ`. There is no acceleration phase in the continuum; the lattice question
     is the open one.
     For the lattice (`Atomistic/NoArrest`), a lower bound on crack advance is now
     proved for the finite undamped chain under constant forces: at any time `T` with
     at least one intact spring, the static equilibrium of the chain with the springs
     intact at `T` exists and is unique (`static_equilibrium_exists`,
     `static_equilibrium_unique`), and if it stretches an intact spring beyond `r`,
     another spring snaps after `T` (`SnappingChain.no_arrest`,
     `SnappingChain.advance`). So the crack cannot arrest in any configuration that is
     statically overloaded. The chain is conservative and does not settle, so the proof
     uses time averages: without further snapping the time integral of the deviation
     from the static state stays bounded (`LinearChain.integral_bdd`). Together with
     the energy bound on the number of snapped springs this brackets the crack advance
     from both sides. The waiting time is bounded explicitly
     (`SnappingChain.snap_within`): the next spring snaps within any `τ` with
     `τ (|w_j| - r) > waitConst`, where `w_j` is the static stretch of the overstretched
     spring and `waitConst = (N+1)² · 2m(1 + 2E/m) · (1/k_p + 1/(2k))`, `E` the energy
     of the deviation from the static state. The bound grows with the chain length, so
     it is not a crack-speed bound uniform in `N`. Still not proved: convergence to the
     steady profile.
   **Biharmonic lattice.** Proved: the exact energy balance, `R ≥ Γ`, the reduction to
   the harmonic formula when no bond passes `d_on`, and existence with exact `R(v)` for
   tip stretch small against `d_on` (`biharmonic_crack_exists`), including the supersonic
   case `k₁ < m w² < k₀` (`supersonic_lattice_crack`), and that no steady crack reaches the
   local sound speed (`steady_crack_subsonic`). The bound on the tip stretch is explicit
   for soft glue, `k_p ≤ k₀/1000` (`biharmonic_crack_exists_explicit`; the factor `F` there
   is an upper bound and is not sharp), and not explicit for stiffer glue. Not proved, and not available in
   closed form in the literature we found: `R(v)` when bonds do pass `d_on`. The harmonic
   proof works because the equation changes at one point (the tip). The bilinear lattice
   changes at two (the tip and the point where the stretch crosses `d_on`), and Slepyan's
   solved problems all have one. In that regime the continuum cohesive-zone result
   (`CohesiveBiharmonic`, `k_p ≪ k`) is the strongest statement here.
   What is proved in that regime are necessary conditions on any steady crack: the energy
   balance for a wave-free wake with any pair potential, and the speed limits of
   `Fracture/UniformWake` (softening lattice: speed at most
   `max(c₁, c₀ √(1 - k_p r²/(k₀ d_on²)))`). Existence of such a crack is proved only with
   bond viscosity, below both sound speeds and for a small stiffness jump
   (`bilinear_viscous_crack_exists`), and without viscosity for the supersonic softening
   crack at one parameter set, at Mach 1.9 and on a short interval of speeds
   (`supersonic_crack_exists`: `k₁ = k₀/4`, `k_p = k₀/10`, Mach 1.9;
   `supersonic_crack_exists_r065`: Mach 1.868237, `r/d_on = 0.65`;
   `supersonic_crack_exists_interval`: every speed from Mach 1.86813 to 1.86830; computer
   assisted). For other parameters and speeds without viscosity it is not proved.
   A perturbative treatment (only the bonds near the tip pass `d_on`) has no regime to
   live in: numerically (`sim/tip_stretch.py`, `k_p/k` from 0.01 to 10, speeds 0.5c to
   0.9c) the largest bond stretch of the steady harmonic crack is attained in the wake,
   not at the tip. So as soon as any bond passes `d_on`, bonds pass it in every period
   of the wake, the wake is a nonlinear periodic wave of the bilinear chain with a
   different wavelength, and the problem is no longer a perturbation of the harmonic
   one.
   The free-part field and bonded-part profile of the continuum model are matched at the
   tip but not packaged as one field.
2. **Lattice to continuum for dynamics** is proved at the level of the dispersion relation
   (convergence, speed limit) and of exact consistency away from the fronts. Convergence of
   lattice *solutions* to the continuum solution is not proved.
3. **Energy** of the moving-crack field is written as the sum over its uniform segments
   (energy density times length), not as an integral of the field's energy density.
4. **Uniqueness** of the moving-crack field as the solution of the initial-boundary value
   problem is not proved; it is shown to be a d'Alembert solution satisfying the boundary
   and jump conditions.
5. Only steady crack speeds; no acceleration phase. In the softening biharmonic case the
   tip strain and the crack speed are characterised by the jump conditions and `G = Γ`,
   but no closed-form speed as a function of the load is derived.
6. The static results (energy minimiser, discrete Griffith criterion) are exact and have
   none of these caveats.

## Extending

* Another potential (Lennard-Jones, Morse, a Tersoff-type bond-order potential on the
  chain): supply a `PairPotential`; `Statics`, `CauchyBorn` and `LatticeConsistency` apply
  as they are. `Fracture/Hellan` needs the stress–strain law to be affine between the tip
  state and the far state, so a genuinely nonlinear potential needs a simple-wave solution
  in place of the single front.
* 2D (modes I, II, III): the scalar structure of this development (displacement field,
  d'Alembert waves, energy flux into the tip) carries over most directly to mode III on a
  harmonic lattice.

## Citation

If you use this library, please cite the paper and the software:

```bibtex
@article{Buehler2026SupersonicFracture,
  author  = {Buehler, Markus J.},
  title   = {Supersonic fracture proved from the interatomic potential},
  year    = {2026},
  note    = {In preparation}
}

@software{Buehler2026MultiscaleFractureLean,
  author  = {Buehler, Markus J.},
  title   = {multiscale-fracture-lean: A {Lean} 4 formalization of dynamic fracture from the interatomic potential},
  year    = {2026},
  version = {v1.0},
  url     = {https://github.com/lamm-mit/multiscale-fracture-lean}
}
```
