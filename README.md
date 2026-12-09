# LatticeFracture

A Lean 4 / Mathlib formalization of one-dimensional dynamic fracture, from an interatomic
pair potential to crack initiation and crack speed, for the harmonic and the biharmonic
potential.

* Lean `v4.36.0`, Mathlib `v4.36.0`.
* 374 theorems, no `sorry`, no added axioms. Every theorem depends only on Lean's three
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked with
  `#print axioms` on all of them.
* Build: `lake build`.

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

What the theorem assumes and does not prove: it is a statement about every steady solution
in the class above. **Existence** of such a solution is not proved (the simulations
converge to one for `v/c` above about 0.22). If the free chain has several real
wavenumbers at the crack speed (lower speeds) the wake has several waves and this class is
the wrong one; the expected formula there is a product of `(ζ_j/ξ_j)^{±2}` with signs
given by the group velocities, which is checked numerically but not proved.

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

## What is NOT proved (read this before citing the result)

1. **The lattice `R(v)` is a theorem about steady solutions. Three things about those
   solutions are not proved**, for different reasons:
   * *Existence of the steady lattice solution.* Not an open problem: Slepyan's
     Wiener–Hopf construction gives it. Not formalized here. It needs the factorization of
     the kernel `(k_p + h(ξ))/h(ξ)` into parts analytic in the upper and lower half planes
     (Cauchy integral of its logarithm on a strip), an inverse Fourier/Paley–Wiener step,
     and the verification that the result solves the lattice equation with the stated
     decay. Only the first step is done (`root_structure`: the real zeros of the kernel).
     Admissibility (no bond ahead of the tip beyond `r`) is checked only numerically in
     the literature, and fails at low speed (next point).
   * *Low speeds.* The several-wave formula is proved (`GenCrack.resistance`), but for
     this very chain Gorbushin & Mishuris (arXiv:1704.08222) find that the steady solutions
     below about 0.27 of the sound speed violate the snapping criterion (a bond ahead of
     the tip is stretched beyond `r` first). So the low-speed formula describes solutions
     of the linear problem that the snapping lattice does not realise.
   * *Approach to the steady state from rest.* Open in the literature. The same authors
     report it from numerical simulations only, together with other regimes (bonds
     breaking in clusters). No proof exists to formalize. What is proved here: if the
     motion is steady, the energy release is `R(v)`.
   **Biharmonic lattice.** Proved: the exact energy balance, `R ≥ Γ`, and the reduction to
   the harmonic formula when no bond passes `d_on`. Not proved, and not available in
   closed form in the literature we found: `R(v)` when bonds do pass `d_on`. The harmonic
   proof works because the equation changes at one point (the tip). The bilinear lattice
   changes at two (the tip and the point where the stretch crosses `d_on`), and Slepyan's
   solved problems all have one. In that regime the continuum cohesive-zone result
   (`CohesiveBiharmonic`, `k_p ≪ k`) is the strongest statement here.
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
