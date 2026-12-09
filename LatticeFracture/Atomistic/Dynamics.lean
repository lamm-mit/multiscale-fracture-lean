/-
# Dynamics of the chain: Newton's equations, phonons, and the speed of sound

* `IsChainMotion`: Newton's equations of motion for the infinite chain with an arbitrary
  pair potential.
* `planeWave_isChainMotion`: plane waves are exact solutions of the harmonic chain when
  frequency and wave number satisfy the dispersion relation `m ω² = 4 k sin²(q a / 2)`.
* `dispersion_le`: no lattice wave has a phase velocity above `a √(k/m)`.
* `tendsto_phaseVelocity`: in the long-wave limit the phase velocity tends to `a √(k/m)`.
* `tendsto_dispersion_continuum`: refining the lattice at fixed continuum modulus and
  density, the lattice dispersion relation converges to the continuum one, `ω = c |q|`.
-/
import LatticeFracture.Atomistic.Potential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace LatticeFracture

open Real Filter Topology

/-- Newton's equations for the infinite chain: there is a velocity field `v` with
`u̇ₙ = vₙ` and `m v̇ₙ = f(uₙ₊₁ - uₙ) - f(uₙ - uₙ₋₁)`, where `f` is the bond force. -/
def IsChainMotion (P : PairPotential) (m : ℝ) (u : ℤ → ℝ → ℝ) : Prop :=
  ∃ v : ℤ → ℝ → ℝ, (∀ n t, HasDerivAt (u n) (v n t) t) ∧
    ∀ n t, HasDerivAt (v n)
      ((P.force (u (n + 1) t - u n t) - P.force (u n t - u (n - 1) t)) / m) t

/-- A plane wave with amplitude `A`, wave number `q` and angular frequency `ω` on a lattice
of spacing `a`. -/
noncomputable def planeWave (A q a ω : ℝ) : ℤ → ℝ → ℝ :=
  fun n t => A * cos (q * (a * n) - ω * t)

/-- **Phonons.**  A plane wave solves Newton's equations of the harmonic chain whenever
`m ω² = 4 k sin²(q a / 2)`. -/
theorem planeWave_isChainMotion {k m : ℝ} (hm : 0 < m) (A q a ω : ℝ)
    (hdisp : m * ω ^ 2 = 4 * k * sin (q * a / 2) ^ 2) :
    IsChainMotion (harmonic k) m (planeWave A q a ω) := by
  refine ⟨fun n t => A * ω * sin (q * (a * n) - ω * t), ?_, ?_⟩
  · intro n t
    have h1 : HasDerivAt (fun s : ℝ => q * (a * n) - ω * s) (-ω) t := by
      have h := ((hasDerivAt_id t).const_mul ω).const_sub (q * (a * n))
      exact h.congr_deriv (by ring)
    have h2 := (h1.cos).const_mul A
    exact h2.congr_deriv (by ring)
  · intro n t
    have h1 : HasDerivAt (fun s : ℝ => q * (a * n) - ω * s) (-ω) t := by
      have h := ((hasDerivAt_id t).const_mul ω).const_sub (q * (a * n))
      exact h.congr_deriv (by ring)
    have h2 := (h1.sin).const_mul (A * ω)
    refine h2.congr_deriv ?_
    have e1 : planeWave A q a ω (n + 1) t = A * cos ((q * (a * n) - ω * t) + q * a) := by
      show A * cos (q * (a * ((n + 1 : ℤ) : ℝ)) - ω * t) = _
      congr 2
      push_cast
      ring
    have em : planeWave A q a ω (n - 1) t = A * cos ((q * (a * n) - ω * t) - q * a) := by
      show A * cos (q * (a * ((n - 1 : ℤ) : ℝ)) - ω * t) = _
      congr 2
      push_cast
      ring
    have e0 : planeWave A q a ω n t = A * cos (q * (a * n) - ω * t) := rfl
    have hc : cos (q * a) = 1 - 2 * sin (q * a / 2) ^ 2 := by
      have h := Real.cos_two_mul (q * a / 2)
      rw [show 2 * (q * a / 2) = q * a by ring] at h
      have h' := Real.cos_sq' (q * a / 2)
      linarith
    simp only [harmonic_force]
    rw [e1, em, e0]
    generalize q * (a * (n : ℝ)) - ω * t = θ
    rw [cos_add, cos_sub, hc, eq_div_iff hm.ne']
    linear_combination (-A * cos θ) * hdisp

/-- The dispersion relation of the harmonic chain, `ω(q) = 2 √(k/m) |sin(q a / 2)|`. -/
noncomputable def dispersion (k m a q : ℝ) : ℝ := 2 * √(k / m) * |sin (q * a / 2)|

theorem dispersion_sq {k m : ℝ} (hk : 0 ≤ k) (hm : 0 < m) (a q : ℝ) :
    m * dispersion k m a q ^ 2 = 4 * k * sin (q * a / 2) ^ 2 := by
  unfold dispersion
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hk hm.le), sq_abs]
  field_ring

/-- Plane waves obeying the dispersion relation are exact motions of the harmonic chain. -/
theorem planeWave_dispersion_isChainMotion {k m : ℝ} (hk : 0 ≤ k) (hm : 0 < m) (A q a : ℝ) :
    IsChainMotion (harmonic k) m (planeWave A q a (dispersion k m a q)) :=
  planeWave_isChainMotion hm A q a _ (dispersion_sq hk hm a q)

/-- The long-wave sound speed of the chain, `c = a √(k/m)`. -/
noncomputable def latticeSoundSpeed (k m a : ℝ) : ℝ := a * √(k / m)

theorem sin_eq_mul_sinc (x : ℝ) : sin x = x * sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx]
    field_ring

/-- `ω(q) = c |q| |sinc(q a / 2)|`. -/
theorem dispersion_eq_sinc {a : ℝ} (ha : 0 < a) (k m q : ℝ) :
    dispersion k m a q = latticeSoundSpeed k m a * |q| * |sinc (q * a / 2)| := by
  unfold dispersion latticeSoundSpeed
  rw [sin_eq_mul_sinc, abs_mul]
  have h : |q * a / 2| = |q| * a / 2 := by
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [h]
  ring

/-- **Lattice waves never outrun the sound speed**: `ω(q) ≤ c |q|`. -/
theorem dispersion_le {a : ℝ} (ha : 0 < a) (k m q : ℝ) :
    dispersion k m a q ≤ latticeSoundSpeed k m a * |q| := by
  rw [dispersion_eq_sinc ha]
  have hc : 0 ≤ latticeSoundSpeed k m a * |q| :=
    mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (abs_nonneg q)
  calc latticeSoundSpeed k m a * |q| * |sinc (q * a / 2)|
      ≤ latticeSoundSpeed k m a * |q| * 1 :=
        mul_le_mul_of_nonneg_left (abs_sinc_le_one _) hc
    _ = latticeSoundSpeed k m a * |q| := mul_one _

/-- **Long-wave limit**: the phase velocity `ω(q)/|q|` tends to `c = a √(k/m)` as `q → 0`. -/
theorem tendsto_phaseVelocity {a : ℝ} (ha : 0 < a) (k m : ℝ) :
    Tendsto (fun q => dispersion k m a q / |q|) (𝓝[≠] 0) (𝓝 (latticeSoundSpeed k m a)) := by
  have hcont : Continuous fun q : ℝ => latticeSoundSpeed k m a * |sinc (q * a / 2)| := by
    have h1 : Continuous fun q : ℝ => q * a / 2 := by fun_prop
    exact continuous_const.mul (continuous_sinc.comp h1).abs
  have h0 : Tendsto (fun q : ℝ => latticeSoundSpeed k m a * |sinc (q * a / 2)|) (𝓝 0)
      (𝓝 (latticeSoundSpeed k m a)) := by
    have h := hcont.tendsto 0
    simpa using h
  refine (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : |q| ≠ 0 := abs_ne_zero.mpr hq
  rw [dispersion_eq_sinc ha]
  field_ring

/-- Sound speed of the lattice obtained by discretising a continuum of modulus `E` and
density `ρ` with spacing `a` (spring constant `E/a`, mass `ρ a`): it is `√(E/ρ)`,
independent of `a`. -/
theorem latticeSoundSpeed_refine {a : ℝ} (ha : 0 < a) (E ρ : ℝ) :
    latticeSoundSpeed (E / a) (ρ * a) a = √(E / ρ) := by
  unfold latticeSoundSpeed
  have h : E / a / (ρ * a) = E / ρ / a ^ 2 := by
    rw [div_div, div_div]
    congr 1
    ring
  rw [h, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
  field_ring

/-- **Continuum limit of the dispersion relation.**  Refining the lattice (`a → 0⁺`) at
fixed modulus `E` and density `ρ`, the frequency of the lattice wave with wave number `q`
converges to the continuum value `√(E/ρ) |q|`. -/
theorem tendsto_dispersion_continuum (E ρ q : ℝ) :
    Tendsto (fun a => dispersion (E / a) (ρ * a) a q) (𝓝[>] 0) (𝓝 (√(E / ρ) * |q|)) := by
  have hcont : Continuous fun a : ℝ => √(E / ρ) * |q| * |sinc (q * a / 2)| := by
    have h1 : Continuous fun a : ℝ => q * a / 2 := by fun_prop
    exact continuous_const.mul (continuous_sinc.comp h1).abs
  have h0 : Tendsto (fun a : ℝ => √(E / ρ) * |q| * |sinc (q * a / 2)|) (𝓝 0)
      (𝓝 (√(E / ρ) * |q|)) := by
    have h := hcont.tendsto 0
    simpa using h
  refine (tendsto_nhdsWithin_of_tendsto_nhds h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [dispersion_eq_sinc (Set.mem_Ioi.mp ha), latticeSoundSpeed_refine (Set.mem_Ioi.mp ha)]

end LatticeFracture
