/-
# Energy balance and speed limit with a nearly flat wake

`Fracture/UniformWake` assumes that the wake converges to a uniformly strained chain.  Here
the wake only has to stay *close* to one: behind some point, every bond stretch and the
velocity stay within `δ` of the mean strain `ε`, and the displacement stays within a bounded
distance of `ε η`.  No convergence and no wave form are assumed.  The first integral of the
lattice then gives the energy balance up to an error of second order in the oscillation
amplitude,

  `|k_p r²/2 - ((k₁ - m w²) ε²/2 + (k₀ - k₁) d_on²/2)| ≤ ((m w² + 3|k₁|)/2) δ²`,

and, for the softening lattice, the speed limit
`k_p r² ≤ (k₀ - m w²) d_on² + 2 k₀ δ²`, which also holds when the wake oscillates across
`d_on` (the first-order effect of the kink has a sign, by concavity of the force).

The terms of first order in the oscillation are an exact derivative of a bounded function,
so they drop out (mean value theorem on longer and longer windows).
-/
import LatticeFracture.Fracture.UniformWake

namespace LatticeFracture

open Filter Topology Set MeasureTheory

section

variable {k m w : ℝ} {U U1 : ℝ → ℝ}

/-- **Flux of a harmonic chain whose state stays within `δ` of a uniform strain.**  If the
flux is constant (`= J`) behind `N`, it differs from the flux of the uniformly strained
chain by at most `((m w² + 3|k|)/2) δ²`. -/
theorem latticeFlux_nearflat {ε δ B N J : ℝ} (hm : 0 ≤ m)
    (hU : ∀ x, HasDerivAt U (U1 x) x) (hc : Continuous U1)
    (hst : ∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ δ)
    (hv : ∀ x, x ≤ N → |U1 x - ε| ≤ δ)
    (hB : ∀ x, x ≤ N → |U x - ε * x| ≤ B)
    (hJ : ∀ η, η ≤ N → latticeFlux k m w U U1 η = J) :
    |J - (m * w ^ 2 - k) / 2 * ε ^ 2| ≤ (m * w ^ 2 + 3 * |k|) / 2 * δ ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hv N le_rfl)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB N le_rfl)
  have hM : 0 ≤ m * w ^ 2 := mul_nonneg hm (sq_nonneg w)
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  set g : ℝ → ℝ := fun x => U x - ε * x with hgdef
  have hg : ∀ x, HasDerivAt g (U1 x - ε) x := fun x => by
    have h1 := (hU x).sub ((hasDerivAt_id x).const_mul ε)
    rw [mul_one] at h1
    exact h1
  have hgc : Continuous g := hUc.sub (continuous_const.mul continuous_id)
  set Dc : ℝ → ℝ := fun y => ∫ s in (y - 1)..y, g s with hDcdef
  have hDc : ∀ y, HasDerivAt Dc (g y - g (y - 1)) y := fun y => cellIntegral_hasDerivAt hgc y
  have hDcc : Continuous Dc := continuous_iff_continuousAt.mpr fun x => (hDc x).continuousAt
  have hf1 : Continuous fun s : ℝ => Dc (s + 1) := hDcc.comp (continuous_id.add continuous_const)
  set K : ℝ → ℝ := fun η => ∫ s in (η - 1)..η, Dc (s + 1) with hKdef
  have hK : ∀ η, HasDerivAt K (Dc (η + 1) - Dc η) η := fun η => by
    have h1 := cellIntegral_hasDerivAt hf1 η
    rw [sub_add_cancel] at h1
    exact h1
  have hDcB : ∀ y, y ≤ N → |Dc y| ≤ B := fun y hy => by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - 1) (b := y)
      (f := g) (C := B) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [Real.norm_eq_abs]; exact hB x (hx.2.trans hy))
    have e1 : |y - (y - 1)| = 1 := by simp
    rw [e1, mul_one, Real.norm_eq_abs] at hb
    exact hb
  have hKB : ∀ η, η ≤ N - 1 → |K η| ≤ B := fun η hη => by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := η - 1) (b := η)
      (f := fun s => Dc (s + 1)) (C := B) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [Real.norm_eq_abs]; exact hDcB (x + 1) (by linarith [hx.2]))
    have e1 : |η - (η - 1)| = 1 := by simp
    rw [e1, mul_one, Real.norm_eq_abs] at hb
    exact hb
  -- pointwise expansion of the flux
  have hexp : ∀ η, η ≤ N →
      |J - (m * w ^ 2 - k) / 2 * ε ^ 2
        - (m * w ^ 2 * ε * (U1 η - ε) - k * ε * (Dc (η + 1) - Dc η))|
        ≤ (m * w ^ 2 + 3 * |k|) / 2 * δ ^ 2 := by
    intro η hη
    have hab : Continuous fun s : ℝ => (U (s + 1) - U s - ε) * (U1 s - ε) :=
      (((hUc.comp (continuous_id.add continuous_const)).sub hUc).sub continuous_const).mul
        (hc.sub continuous_const)
    have ha : Continuous fun s : ℝ => ε * (U (s + 1) - U s - ε) :=
      continuous_const.mul
        (((hUc.comp (continuous_id.add continuous_const)).sub hUc).sub continuous_const)
    have hu : Continuous fun s : ℝ => ε * U1 s := continuous_const.mul hc
    have hsum : Continuous fun s : ℝ => ε * U1 s + ε * (U (s + 1) - U s - ε) := hu.add ha
    have e0 : (∫ s in (η - 1)..η, bondPower U U1 s)
        = ∫ s in (η - 1)..η, ((ε * U1 s + ε * (U (s + 1) - U s - ε))
          + (U (s + 1) - U s - ε) * (U1 s - ε)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold bondPower; ring
    have e1 : (∫ s in (η - 1)..η, ε * U1 s) = ε * (U η - U (η - 1)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hU x)
          (hc.intervalIntegrable _ _)]
    have e2 : (∫ s in (η - 1)..η, ε * (U (s + 1) - U s - ε)) = ε * (Dc (η + 1) - Dc η) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ x ∈ uIcc (η - 1) η,
          HasDerivAt (fun s : ℝ => Dc (s + 1)) (U (x + 1) - U x - ε) x := fun x _ => by
        have h1 := (hDc (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
        have e : (g (x + 1) - g (x + 1 - 1)) * 1 = U (x + 1) - U x - ε := by
          rw [hgdef]; simp only [add_sub_cancel_right]; ring
        rw [e] at h1
        exact h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((hUc.comp (continuous_id.add continuous_const)).sub hUc).sub
          continuous_const).intervalIntegrable _ _)]
      rw [sub_add_cancel]
    set R : ℝ := ∫ s in (η - 1)..η, (U (s + 1) - U s - ε) * (U1 s - ε) with hR
    have hRb : |R| ≤ δ ^ 2 := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := η - 1) (b := η)
        (f := fun s => (U (s + 1) - U s - ε) * (U1 s - ε)) (C := δ ^ 2) (fun x hx => by
          rw [uIoc_of_le (by linarith)] at hx
          have hx' : x ≤ N := hx.2.trans hη
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hst x hx') (hv x hx') (abs_nonneg _) hδ)
      have e1 : |η - (η - 1)| = 1 := by simp
      rw [e1, mul_one, Real.norm_eq_abs] at hb
      exact hb
    have hbp : (∫ s in (η - 1)..η, bondPower U U1 s)
        = ε * (U η - U (η - 1)) + ε * (Dc (η + 1) - Dc η) + R := by
      rw [e0, intervalIntegral.integral_add (hsum.intervalIntegrable _ _)
        (hab.intervalIntegrable _ _),
        intervalIntegral.integral_add (hu.intervalIntegrable _ _) (ha.intervalIntegrable _ _),
        e1, e2]
    have hJη := hJ η hη
    unfold latticeFlux at hJη
    rw [hbp] at hJη
    have hb1 := hv η hη
    have ha1 : |U η - U (η - 1) - ε| ≤ δ := by
      have := hst (η - 1) (by linarith)
      rwa [sub_add_cancel] at this
    set b : ℝ := U1 η - ε with hb
    set a : ℝ := U η - U (η - 1) - ε with ha'
    have eU1 : U1 η = ε + b := by rw [hb]; ring
    have eUa : U η - U (η - 1) = ε + a := by rw [ha']; ring
    rw [eU1, eUa] at hJη
    have key : J - (m * w ^ 2 - k) / 2 * ε ^ 2
        - (m * w ^ 2 * ε * b - k * ε * (Dc (η + 1) - Dc η))
        = m * w ^ 2 / 2 * b ^ 2 - k * R + k / 2 * a ^ 2 := by
      rw [← hJη]; ring
    rw [key]
    have hb2 : b ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have ha2 : a ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have t1 : |m * w ^ 2 / 2 * b ^ 2| ≤ m * w ^ 2 / 2 * δ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)
    have t2 : |k * R| ≤ |k| * δ ^ 2 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hRb (abs_nonneg k)
    have t3 : |k / 2 * a ^ 2| ≤ |k| / 2 * δ ^ 2 := by
      rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left ha2 (by positivity)
    calc |m * w ^ 2 / 2 * b ^ 2 - k * R + k / 2 * a ^ 2|
        ≤ |m * w ^ 2 / 2 * b ^ 2| + |k * R| + |k / 2 * a ^ 2| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (m * w ^ 2 + 3 * |k|) / 2 * δ ^ 2 := by linarith
  -- the first-order terms are the derivative of a bounded function
  set Φ : ℝ → ℝ := fun η => m * w ^ 2 * ε * g η - k * ε * K η with hΦ
  have hΦd : ∀ η, HasDerivAt Φ (m * w ^ 2 * ε * (U1 η - ε) - k * ε * (Dc (η + 1) - Dc η)) η :=
    fun η => ((hg η).const_mul _).sub ((hK η).const_mul _)
  set Fb : ℝ := (m * w ^ 2 * |ε| + |k| * |ε|) * B with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  have hΦB : ∀ η, η ≤ N - 1 → |Φ η| ≤ Fb := fun η hη => by
    have h1 : |m * w ^ 2 * ε * g η| ≤ m * w ^ 2 * |ε| * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (hB η (by linarith)) (by positivity)
    have h2 : |k * ε * K η| ≤ |k| * |ε| * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hKB η hη) (by positivity)
    calc |Φ η| ≤ |m * w ^ 2 * ε * g η| + |k * ε * K η| := abs_sub _ _
      _ ≤ Fb := by rw [hFb]; linarith
  refine le_of_forall_pos_le_add fun e he => ?_
  set L : ℝ := (2 * Fb + 1) / e with hL
  have hLpos : 0 < L := by positivity
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope Φ
    (fun η => m * w ^ 2 * ε * (U1 η - ε) - k * ε * (Dc (η + 1) - Dc η))
    (show N - 1 - L < N - 1 by linarith)
    (continuous_iff_continuousAt.mpr fun x => (hΦd x).continuousAt).continuousOn
    (fun x _ => hΦd x)
  have hξN : ξ ≤ N := by linarith [hξ.2]
  have h1 := hexp ξ hξN
  rw [hξe] at h1
  have e3 : N - 1 - (N - 1 - L) = L := by ring
  rw [e3] at h1
  have h2 : |(Φ (N - 1) - Φ (N - 1 - L)) / L| ≤ e := by
    rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    have h3 : |Φ (N - 1) - Φ (N - 1 - L)| ≤ 2 * Fb := by
      have := hΦB (N - 1) le_rfl
      have := hΦB (N - 1 - L) (by linarith)
      calc |Φ (N - 1) - Φ (N - 1 - L)| ≤ |Φ (N - 1)| + |Φ (N - 1 - L)| := abs_sub _ _
        _ ≤ 2 * Fb := by linarith
    have h4 : e * L = 2 * Fb + 1 := by rw [hL]; field_simp
    linarith
  have h5 := abs_sub_abs_le_abs_sub (J - (m * w ^ 2 - k) / 2 * ε ^ 2)
    ((Φ (N - 1) - Φ (N - 1 - L)) / L)
  linarith

end

section

variable {P : PairPotential} {m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- A bounded primitive of the cell average of the bond-stretch fluctuation. -/
theorem cell_primitive {g : ℝ → ℝ} {B N : ℝ} (hgc : Continuous g)
    (hB : ∀ x, x ≤ N → |g x| ≤ B) :
    ∃ K : ℝ → ℝ, (∀ η, HasDerivAt K (∫ s in (η - 1)..η, (g (s + 1) - g s)) η)
      ∧ ∀ η, η ≤ N - 1 → |K η| ≤ B := by
  set Dc : ℝ → ℝ := fun y => ∫ s in (y - 1)..y, g s with hDcdef
  have hDc : ∀ y, HasDerivAt Dc (g y - g (y - 1)) y := fun y => cellIntegral_hasDerivAt hgc y
  have hDcc : Continuous Dc := continuous_iff_continuousAt.mpr fun x => (hDc x).continuousAt
  have hf1 : Continuous fun s : ℝ => Dc (s + 1) := hDcc.comp (continuous_id.add continuous_const)
  have hDcB : ∀ y, y ≤ N → |Dc y| ≤ B := fun y hy => by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y - 1) (b := y)
      (f := g) (C := B) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [Real.norm_eq_abs]; exact hB x (hx.2.trans hy))
    have e1 : |y - (y - 1)| = 1 := by simp
    rw [e1, mul_one, Real.norm_eq_abs] at hb
    exact hb
  refine ⟨fun η => ∫ s in (η - 1)..η, Dc (s + 1), fun η => ?_, fun η hη => ?_⟩
  · have h1 := cellIntegral_hasDerivAt hf1 η
    rw [sub_add_cancel] at h1
    have hd : ∀ x ∈ uIcc (η - 1) η,
        HasDerivAt (fun s : ℝ => Dc (s + 1)) (g (x + 1) - g x) x := fun x _ => by
      have h2 := (hDc (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
      rw [mul_one, add_sub_cancel_right] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hgc.comp (continuous_id.add continuous_const)).sub hgc).intervalIntegrable _ _),
      sub_add_cancel]
    exact h1
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := η - 1) (b := η)
      (f := fun s => Dc (s + 1)) (C := B) (fun x hx => by
        rw [uIoc_of_le (by linarith)] at hx
        rw [Real.norm_eq_abs]; exact hDcB (x + 1) (by linarith [hx.2]))
    have e1 : |η - (η - 1)| = 1 := by simp
    rw [e1, mul_one, Real.norm_eq_abs] at hb
    exact hb

/-- **Energy inequality with a nearly flat wake, any softening pair potential.**  Suppose
that on `[ε - δ, ε + δ]` the force lies below a line through `(ε, σ(ε))` (concave force),
is Lipschitz with constant `Λ`, and the energy lies above its tangent at `ε` (convex
energy).  If behind some point all bond stretches and the velocity stay within `δ` of
`ε ≥ 0` and the displacement stays within a bounded distance of `ε η`, then

  `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2 + Λ δ²`.

The wake need not converge, and no wave form is assumed. -/
theorem SteadyNonlinearCrack.nearflat_wake_le {r ε δ B N q Λ : ℝ}
    (h : SteadyNonlinearCrack P m kp w U U1 U2) (hf : Continuous P.force) (hm : 0 ≤ m)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hst : ∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ δ)
    (hv : ∀ x, x ≤ N → |U1 x - ε| ≤ δ)
    (hB : ∀ x, x ≤ N → |U x - ε * x| ≤ B)
    (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ)
    (hconc : ∀ a, |a| ≤ δ → P.force (ε + a) ≤ P.force ε + q * a)
    (hlip : ∀ a, |a| ≤ δ → |P.force (ε + a) - P.force ε| ≤ Λ * |a|)
    (hconv : ∀ a, |a| ≤ δ → P.energy ε + P.force ε * a ≤ P.energy (ε + a)) :
    kp / 2 * r ^ 2 ≤ P.force ε * ε - P.energy ε - m * w ^ 2 / 2 * ε ^ 2 + Λ * δ ^ 2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hv N le_rfl)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB N le_rfl)
  have hM : 0 ≤ m * w ^ 2 := mul_nonneg hm (sq_nonneg w)
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hc := h.cont1
  have hflux := h.flux_eq hf hU0 hU1
  set g : ℝ → ℝ := fun x => U x - ε * x with hgdef
  have hg : ∀ x, HasDerivAt g (U1 x - ε) x := fun x => by
    have h1 := (h.deriv x).sub ((hasDerivAt_id x).const_mul ε)
    rw [mul_one] at h1
    exact h1
  have hgc : Continuous g := hUc.sub (continuous_const.mul continuous_id)
  obtain ⟨K, hK, hKB⟩ := cell_primitive hgc hB
  have hstc : Continuous fun s : ℝ => U (s + 1) - U s :=
    (hUc.comp (continuous_id.add continuous_const)).sub hUc
  have hgg : ∀ s, g (s + 1) - g s = U (s + 1) - U s - ε := fun s => by rw [hgdef]; ring
  -- pointwise inequality for the flux
  have hexp : ∀ η, η ≤ N → η ≤ 0 →
      m * w ^ 2 * ε * (U1 η - ε) - ε * q * (∫ s in (η - 1)..η, (g (s + 1) - g s))
        ≤ -(kp / 2 * r ^ 2) - (m * w ^ 2 / 2 * ε ^ 2 - P.force ε * ε + P.energy ε)
          + Λ * δ ^ 2 := by
    intro η hη hη0
    have hfp : Continuous (forcePower P U U1) := forcePower_continuous hf hUc hc
    have hrhs : Continuous fun s : ℝ =>
        P.force ε * U1 s + ε * q * (g (s + 1) - g s) + Λ * δ ^ 2 :=
      ((continuous_const.mul hc).add (continuous_const.mul
        ((hgc.comp (continuous_id.add continuous_const)).sub hgc))).add continuous_const
    have hmono : (∫ s in (η - 1)..η, forcePower P U U1 s)
        ≤ ∫ s in (η - 1)..η, (P.force ε * U1 s + ε * q * (g (s + 1) - g s) + Λ * δ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hfp.intervalIntegrable _ _)
        (hrhs.intervalIntegrable _ _) fun s hs => ?_
      have hs' : s ≤ N := hs.2.trans hη
      have ha := hst s hs'
      have hb := hv s hs'
      set a : ℝ := U (s + 1) - U s - ε with hadef
      set b : ℝ := U1 s - ε with hbdef
      have e1 : U (s + 1) - U s = ε + a := by rw [hadef]; ring
      have e2 : U1 s = ε + b := by rw [hbdef]; ring
      have c1 := hconc a ha
      have c2 := hlip a ha
      unfold forcePower
      rw [hgg s, e1]
      set ψ : ℝ := P.force (ε + a) - P.force ε with hψ
      have hψ1 : ψ ≤ q * a := by rw [hψ]; linarith
      have hψb : ψ * b ≤ Λ * δ ^ 2 := by
        have h1 : |ψ * b| ≤ Λ * δ * δ := by
          rw [abs_mul]
          exact mul_le_mul (c2.trans (mul_le_mul_of_nonneg_left ha hΛ)) hb (abs_nonneg _)
            (mul_nonneg hΛ hδ)
        have := (le_abs_self _).trans h1
        nlinarith
      have hψε : ψ * ε ≤ q * a * ε := mul_le_mul_of_nonneg_right hψ1 hε
      have e3 : P.force (ε + a) * U1 s = P.force ε * U1 s + ψ * ε + ψ * b := by
        rw [hψ, e2]; ring
      rw [e3]
      linarith
    have hint : (∫ s in (η - 1)..η, (P.force ε * U1 s + ε * q * (g (s + 1) - g s) + Λ * δ ^ 2))
        = P.force ε * (U η - U (η - 1))
          + ε * q * (∫ s in (η - 1)..η, (g (s + 1) - g s)) + Λ * δ ^ 2 := by
      have i1 : Continuous fun s : ℝ => P.force ε * U1 s := continuous_const.mul hc
      have i2 : Continuous fun s : ℝ => ε * q * (g (s + 1) - g s) :=
        continuous_const.mul ((hgc.comp (continuous_id.add continuous_const)).sub hgc)
      have i12 : Continuous fun s : ℝ => P.force ε * U1 s + ε * q * (g (s + 1) - g s) :=
        i1.add i2
      rw [intervalIntegral.integral_add (i12.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.deriv x)
          (hc.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp
    have hJη := hflux η hη0
    unfold nlFlux at hJη
    rw [htip] at hJη
    have ha1 : |U η - U (η - 1) - ε| ≤ δ := by
      have := hst (η - 1) (by linarith)
      rwa [sub_add_cancel] at this
    have hcv := hconv _ ha1
    rw [show ε + (U η - U (η - 1) - ε) = U η - U (η - 1) by ring] at hcv
    have hsq : m * w ^ 2 / 2 * ε ^ 2 + m * w ^ 2 * ε * (U1 η - ε)
        ≤ m * w ^ 2 / 2 * (U1 η * U1 η) := by
      nlinarith [mul_nonneg hM (sq_nonneg (U1 η - ε))]
    rw [hint] at hmono
    nlinarith
  -- the left side is the derivative of a bounded function
  set Φ : ℝ → ℝ := fun η => m * w ^ 2 * ε * g η - ε * q * K η with hΦ
  have hΦd : ∀ η, HasDerivAt Φ (m * w ^ 2 * ε * (U1 η - ε)
      - ε * q * (∫ s in (η - 1)..η, (g (s + 1) - g s))) η :=
    fun η => ((hg η).const_mul _).sub ((hK η).const_mul _)
  set Fb : ℝ := (m * w ^ 2 * |ε| + |ε| * |q|) * B with hFb
  have hFb0 : 0 ≤ Fb := by positivity
  have hΦB : ∀ η, η ≤ N - 1 → |Φ η| ≤ Fb := fun η hη => by
    have h1 : |m * w ^ 2 * ε * g η| ≤ m * w ^ 2 * |ε| * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (hB η (by linarith)) (by positivity)
    have h2 : |ε * q * K η| ≤ |ε| * |q| * B := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hKB η hη) (by positivity)
    calc |Φ η| ≤ |m * w ^ 2 * ε * g η| + |ε * q * K η| := abs_sub _ _
      _ ≤ Fb := by rw [hFb]; linarith
  set T : ℝ := min (N - 1) 0 with hT
  have hTN : T ≤ N - 1 := min_le_left _ _
  have hT0 : T ≤ 0 := min_le_right _ _
  suffices hX : ∀ e : ℝ, 0 < e →
      -e ≤ -(kp / 2 * r ^ 2) - (m * w ^ 2 / 2 * ε ^ 2 - P.force ε * ε + P.energy ε)
        + Λ * δ ^ 2 by
    by_contra hcon
    push_neg at hcon
    have := hX ((kp / 2 * r ^ 2 - (P.force ε * ε - P.energy ε - m * w ^ 2 / 2 * ε ^ 2
      + Λ * δ ^ 2)) / 2) (by linarith)
    linarith
  intro e he
  set L : ℝ := (2 * Fb + 1) / e with hL
  have hLpos : 0 < L := by positivity
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope Φ
    (fun η => m * w ^ 2 * ε * (U1 η - ε) - ε * q * (∫ s in (η - 1)..η, (g (s + 1) - g s)))
    (show T - L < T by linarith)
    (continuous_iff_continuousAt.mpr fun x => (hΦd x).continuousAt).continuousOn
    (fun x _ => hΦd x)
  have h1 := hexp ξ (by linarith [hξ.2]) (by linarith [hξ.2])
  rw [hξe] at h1
  have e3 : T - (T - L) = L := by ring
  rw [e3] at h1
  have h2 : |(Φ T - Φ (T - L)) / L| ≤ e := by
    rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    have h3 : |Φ T - Φ (T - L)| ≤ 2 * Fb := by
      have := hΦB T hTN
      have := hΦB (T - L) (by linarith)
      calc |Φ T - Φ (T - L)| ≤ |Φ T| + |Φ (T - L)| := abs_sub _ _
        _ ≤ 2 * Fb := by linarith
    have h4 : e * L = 2 * Fb + 1 := by rw [hL]; field_simp
    linarith
  linarith [(abs_le.mp h2).1]

end

section biharmonic

variable {k₀ k₁ don m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **Energy balance, nearly flat wake on the large-stretch branch.** -/
theorem biharmonic_nearflat_wake_upper {r ε δ B N : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2) (hm : 0 ≤ m)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hst : ∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ δ)
    (hv : ∀ x, x ≤ N → |U1 x - ε| ≤ δ)
    (hB : ∀ x, x ≤ N → |U x - ε * x| ≤ B)
    (hup : don ≤ ε - δ) :
    |kp / 2 * r ^ 2 - ((k₁ - m * w ^ 2) / 2 * ε ^ 2 + (k₀ - k₁) / 2 * don ^ 2)|
      ≤ (m * w ^ 2 + 3 * |k₁|) / 2 * δ ^ 2 := by
  have hflux := h.flux_eq (biharmonicForce_continuous k₀ k₁ don) hU0 hU1
  set N' : ℝ := min N 0 with hN'
  have hJ : ∀ η, η ≤ N' → latticeFlux k₁ m w U U1 η
      = -(kp / 2 * (U 0 * U 0)) - (k₁ - k₀) / 2 * don ^ 2 := by
    intro η hη
    have hηN : η ≤ N := hη.trans (min_le_left _ _)
    have e := nlFlux_upper (k₀ := k₀) (k₁ := k₁) (m := m) (w := w) hdon h.deriv h.cont1
      (η := η) fun s _ hs => by
        have := abs_le.mp (hst s (hs.trans hηN))
        linarith [this.1]
    rw [hflux η (hη.trans (min_le_right _ _))] at e
    linarith
  have key := latticeFlux_nearflat (k := k₁) (w := w) hm h.deriv h.cont1
    (fun x hx => hst x (hx.trans (min_le_left _ _)))
    (fun x hx => hv x (hx.trans (min_le_left _ _)))
    (fun x hx => hB x (hx.trans (min_le_left _ _))) hJ
  rw [htip] at key
  rw [← abs_neg]
  have e : -(kp / 2 * r ^ 2 - ((k₁ - m * w ^ 2) / 2 * ε ^ 2 + (k₀ - k₁) / 2 * don ^ 2))
      = -(kp / 2 * (-r * -r)) - (k₁ - k₀) / 2 * don ^ 2 - (m * w ^ 2 - k₁) / 2 * ε ^ 2 := by
    ring
  rw [e]; exact key

/-- **Energy balance, nearly flat wake on the small-stretch branch.** -/
theorem biharmonic_nearflat_wake_lower {r ε δ B N : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2) (hm : 0 ≤ m)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hst : ∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ δ)
    (hv : ∀ x, x ≤ N → |U1 x - ε| ≤ δ)
    (hB : ∀ x, x ≤ N → |U x - ε * x| ≤ B)
    (hlow : ε + δ ≤ don) :
    |kp / 2 * r ^ 2 - (k₀ - m * w ^ 2) / 2 * ε ^ 2| ≤ (m * w ^ 2 + 3 * |k₀|) / 2 * δ ^ 2 := by
  have hflux := h.flux_eq (biharmonicForce_continuous k₀ k₁ don) hU0 hU1
  set N' : ℝ := min N 0 with hN'
  have hJ : ∀ η, η ≤ N' → latticeFlux k₀ m w U U1 η = -(kp / 2 * (U 0 * U 0)) := by
    intro η hη
    have hηN : η ≤ N := hη.trans (min_le_left _ _)
    have e := nlFlux_lower (k₀ := k₀) (k₁ := k₁) (m := m) (w := w) hdon h.deriv h.cont1
      (η := η) fun s _ hs => by
        have := abs_le.mp (hst s (hs.trans hηN))
        linarith [this.2]
    rw [hflux η (hη.trans (min_le_right _ _))] at e
    linarith
  have key := latticeFlux_nearflat (k := k₀) (w := w) hm h.deriv h.cont1
    (fun x hx => hst x (hx.trans (min_le_left _ _)))
    (fun x hx => hv x (hx.trans (min_le_left _ _)))
    (fun x hx => hB x (hx.trans (min_le_left _ _))) hJ
  rw [htip] at key
  rw [← abs_neg]
  have e : -(kp / 2 * r ^ 2 - (k₀ - m * w ^ 2) / 2 * ε ^ 2)
      = -(kp / 2 * (-r * -r)) - (m * w ^ 2 - k₀) / 2 * ε ^ 2 := by ring
  rw [e]; exact key

/-- The bilinear force with `k₁ ≤ k₀` is concave: it lies below each of its tangents. -/
theorem biharmonicForce_le_tangent (hk : k₁ ≤ k₀) (x y : ℝ) :
    biharmonicForce k₀ k₁ don y
      ≤ biharmonicForce k₀ k₁ don x + (if x < don then k₀ else k₁) * (y - x) := by
  have hk' : 0 ≤ k₀ - k₁ := sub_nonneg.mpr hk
  by_cases hx : x < don
  · rw [if_pos hx, biharmonicForce_lower hx.le]
    rcases le_total y don with hy | hy
    · rw [biharmonicForce_lower hy]; linarith
    · rw [biharmonicForce_upper hy]
      nlinarith [mul_nonneg hk' (sub_nonneg.mpr hy)]
  · rw [if_neg hx, biharmonicForce_upper (not_lt.mp hx)]
    rcases le_total y don with hy | hy
    · rw [biharmonicForce_lower hy]
      nlinarith [mul_nonneg hk' (sub_nonneg.mpr hy)]
    · rw [biharmonicForce_upper hy]; linarith

/-- The bilinear force with `0 ≤ k₁ ≤ k₀` is Lipschitz with constant `k₀`. -/
theorem biharmonicForce_lipschitz (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀) (x y : ℝ) :
    |biharmonicForce k₀ k₁ don y - biharmonicForce k₀ k₁ don x| ≤ k₀ * |y - x| := by
  have hk' : 0 ≤ k₀ - k₁ := sub_nonneg.mpr hk
  have hk₀ : 0 ≤ k₀ := hk₁.trans hk
  -- monotone with slope between 0 and k₀
  have key : ∀ u v : ℝ, u ≤ v →
      0 ≤ biharmonicForce k₀ k₁ don v - biharmonicForce k₀ k₁ don u ∧
      biharmonicForce k₀ k₁ don v - biharmonicForce k₀ k₁ don u ≤ k₀ * (v - u) := by
    intro u v huv
    have huv' : 0 ≤ v - u := sub_nonneg.mpr huv
    rcases le_total v don with hv | hv
    · rw [biharmonicForce_lower hv, biharmonicForce_lower (huv.trans hv)]
      constructor <;> nlinarith [mul_nonneg hk₀ huv']
    · rcases le_total u don with hu | hu
      · rw [biharmonicForce_upper hv, biharmonicForce_lower hu]
        constructor <;> nlinarith [mul_nonneg hk₁ (sub_nonneg.mpr hv),
          mul_nonneg hk' (sub_nonneg.mpr hu), mul_nonneg hk' (sub_nonneg.mpr hv)]
      · rw [biharmonicForce_upper hv, biharmonicForce_upper hu]
        constructor <;> nlinarith [mul_nonneg hk₁ huv', mul_nonneg hk' huv']
  rcases le_total x y with hxy | hxy
  · have := key x y hxy
    rw [abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact this.2
  · have := key y x hxy
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact this.2

/-- The bilinear energy with `0 ≤ k₁ ≤ k₀` is convex: it lies above each of its tangents. -/
theorem biharmonicEnergy_ge_tangent (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀) (x y : ℝ) :
    biharmonicEnergy k₀ k₁ don x + biharmonicForce k₀ k₁ don x * (y - x)
      ≤ biharmonicEnergy k₀ k₁ don y := by
  have hk' : 0 ≤ k₀ - k₁ := sub_nonneg.mpr hk
  have hk₀ : 0 ≤ k₀ := hk₁.trans hk
  have elow : ∀ s : ℝ, s ≤ don → biharmonicEnergy k₀ k₁ don s = k₀ / 2 * s ^ 2 := fun s hs => by
    unfold biharmonicEnergy; rw [if_pos hs]
  rcases le_total x don with hx | hx
  · rw [elow x hx, biharmonicForce_lower hx]
    rcases le_total y don with hy | hy
    · rw [elow y hy]
      nlinarith [mul_nonneg hk₀ (sq_nonneg (y - x))]
    · rw [biharmonicEnergy_upper hy]
      have h4 : (y - don) ^ 2 ≤ (y - x) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg hk₁ (sq_nonneg (y - x)), mul_nonneg hk' (sub_nonneg.mpr h4)]
  · rw [biharmonicEnergy_upper hx, biharmonicForce_upper hx]
    rcases le_total y don with hy | hy
    · rw [elow y hy]
      nlinarith [mul_nonneg hk₁ (sq_nonneg (x - y)), mul_nonneg hk' (sq_nonneg (y - don))]
    · rw [biharmonicEnergy_upper hy]
      nlinarith [mul_nonneg hk₁ (sq_nonneg (y - x))]

/-- **Speed limit with a nearly flat wake, wherever the wake sits relative to `d_on`.**
Softening bilinear lattice (`0 ≤ k₁ ≤ k₀`), crack speed between the two sound speeds
(`k₁ ≤ m w² ≤ k₀`), tensile mean wake strain.  If behind some point every bond stretch and
the velocity stay within `δ` of the mean strain and the displacement stays within a bounded
distance of `ε η`, then `k_p r² ≤ (k₀ - m w²) d_on² + 2 k₀ δ²`.  The wake may oscillate
across `d_on`; nothing is assumed about the bonds near the tip. -/
theorem nearflat_speed_limit {r ε δ B N : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2) (hm : 0 ≤ m)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hst : ∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ δ)
    (hv : ∀ x, x ≤ N → |U1 x - ε| ≤ δ)
    (hB : ∀ x, x ≤ N → |U x - ε * x| ≤ B)
    (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀) (hfast : k₁ ≤ m * w ^ 2) (hsub : m * w ^ 2 ≤ k₀)
    (hε : 0 ≤ ε) :
    kp * r ^ 2 ≤ (k₀ - m * w ^ 2) * don ^ 2 + 2 * k₀ * δ ^ 2 := by
  have hk₀ : 0 ≤ k₀ := hk₁.trans hk
  have hb := h.nearflat_wake_le (biharmonicForce_continuous k₀ k₁ don) hm hU0 hU1 htip hst hv hB
    hε hk₀ (q := if ε < don then k₀ else k₁)
    (fun a _ => by
      have := biharmonicForce_le_tangent (don := don) hk ε (ε + a)
      rwa [add_sub_cancel_left] at this)
    (fun a _ => by
      have := biharmonicForce_lipschitz (don := don) hk₁ hk ε (ε + a)
      rwa [add_sub_cancel_left] at this)
    (fun a _ => by
      have := biharmonicEnergy_ge_tangent (don := don) hk₁ hk ε (ε + a)
      rwa [add_sub_cancel_left] at this)
  change kp / 2 * r ^ 2 ≤ biharmonicForce k₀ k₁ don ε * ε - biharmonicEnergy k₀ k₁ don ε
    - m * w ^ 2 / 2 * ε ^ 2 + k₀ * δ ^ 2 at hb
  rcases le_total ε don with hle | hge
  · have he : biharmonicEnergy k₀ k₁ don ε = k₀ / 2 * ε ^ 2 := by
      unfold biharmonicEnergy; rw [if_pos hle]
    rw [biharmonicForce_lower hle, he] at hb
    have hsq : ε ^ 2 ≤ don ^ 2 := pow_le_pow_left₀ hε hle 2
    have := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hsub)
    linarith
  · rw [biharmonicForce_upper hge, biharmonicEnergy_upper hge] at hb
    have hsq : don ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hdon hge 2
    have := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hfast)
    linarith

end biharmonic

end LatticeFracture
