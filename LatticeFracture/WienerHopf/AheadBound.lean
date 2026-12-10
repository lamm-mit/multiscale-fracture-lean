/-
Explicit bounds for the harmonic tip profile ahead of the tip: if the transform of the
profile ahead has a nonnegative real part, the real profile is largest at the tip
(`WHData.re_UcF_ahead_le`); the tip value is fixed by the exact resistance
(`WHData.tip_value_sq`); and the slope ahead of the tip grows at most linearly with an
explicit rate (`WHData.U1cF_ahead_le`).
-/
import LatticeFracture.WienerHopf.WeakAdmissible

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

/-- **The profile is largest at the tip.**  If the transform of the profile ahead of the tip
has a nonnegative real part on the real axis (bounded by a Lorentzian), then the real part of
the profile at every point ahead of the tip is at most its value at the tip, in absolute
value. -/
theorem WHData.re_UcF_ahead_le (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) {β Cu : ℝ} (hβ : 0 < β)
    (hpos : ∀ x : ℝ, 0 ≤ (Up Lp x).re)
    (hbd : ∀ x : ℝ, (Up Lp x).re ≤ Cu / (x ^ 2 + β ^ 2)) {η : ℝ} (hη : 0 ≤ η) :
    |(UcF k b kp σ Lp η).re| ≤ (UcF k b kp σ Lp 0).re := by
  have hσ := W.hσ
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, Uc = UcF k b kp σ Lp := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun η => (Uc η).re := ⟨_, rfl⟩
  obtain ⟨Cd, hd⟩ := W.decay
  rw [← hUc] at hd
  have hUcc : Continuous Uc := by rw [hUc]; exact W.UcF_continuous
  have eb : ExpBdd Uc Cd (-(σ / 4)) := fun s _ => (hd s).1
  have huc : Continuous u := by rw [hu]; exact Complex.continuous_re.comp hUcc
  have hub : ∀ s, 0 ≤ s → |u s| ≤ Cd * Real.exp (-(σ / 4) * s) := fun s _ => by
    rw [hu]; exact (Complex.abs_re_le_norm _).trans (hd s).1
  have hCu : 0 ≤ Cu := by
    have h1 := (hpos 0).trans (hbd 0)
    have h2 : (0 : ℝ) < 0 ^ 2 + β ^ 2 := by positivity
    exact (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h2))
  have hlap : ∀ x : ℝ, (lap (fun s => (u s : ℂ)) x).re
      = ((Up Lp x).re + (Up Lp ((-x : ℝ) : ℂ)).re) / 2 := by
    intro x
    rw [hu]
    have := lap_re hUcc eb (by linarith) x
    rw [hUc, W.lap_UcF_real x, W.lap_UcF_real (-x)] at this
    rw [hUc]; exact this
  have hposu : ∀ x : ℝ, 0 ≤ (lap (fun s => (u s : ℂ)) x).re := fun x => by
    rw [hlap]; have := hpos x; have := hpos (-x); linarith
  have hUpc : Continuous fun x : ℝ => (Up Lp x).re := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    have h1 : ContinuousAt (Up Lp) (x : ℂ) :=
      (W.Up_differentiableAt (by simp only [ofReal_im]; linarith)).continuousAt
    exact ContinuousAt.comp (g := Up Lp) h1 continuous_ofReal.continuousAt
  have hintu : Integrable fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re := by
    have hfun : (fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re)
        = fun x : ℝ => ((Up Lp x).re + (Up Lp ((-x : ℝ) : ℂ)).re) / 2 := funext hlap
    rw [hfun]
    have hcont : Continuous fun x : ℝ => ((Up Lp x).re + (Up Lp ((-x : ℝ) : ℂ)).re) / 2 :=
      (hUpc.add (hUpc.comp continuous_neg)).div_const 2
    refine (integrable_bound_inv (Cu * (1 + 1 / β ^ 2))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h1 := hpos x
    have h2 := hpos (-x)
    have h3 := hbd x
    have h4 := hbd (-x)
    rw [neg_sq] at h4
    rw [Real.norm_of_nonneg (by linarith)]
    have hD : 0 < x ^ 2 + β ^ 2 := by positivity
    have h5 : Cu / (x ^ 2 + β ^ 2) ≤ Cu * (1 + 1 / β ^ 2) / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ hD (by positivity)]
      have hb1 : 1 / β ^ 2 * β ^ 2 = 1 := by field_simp
      have ht : 0 ≤ 1 / β ^ 2 := by positivity
      have h8 : 1 + x ^ 2 ≤ (1 + 1 / β ^ 2) * (x ^ 2 + β ^ 2) := by
        nlinarith [mul_nonneg ht (sq_nonneg x), sq_nonneg β]
      calc Cu * (1 + x ^ 2) ≤ Cu * ((1 + 1 / β ^ 2) * (x ^ 2 + β ^ 2)) :=
            mul_le_mul_of_nonneg_left h8 hCu
        _ = Cu * (1 + 1 / β ^ 2) * (x ^ 2 + β ^ 2) := by ring
    linarith
  have h := even_ext_inversion huc (by linarith : 0 < σ / 4) hub hintu hη
  have h0 := even_ext_inversion huc (by linarith : 0 < σ / 4) hub hintu (le_refl (0 : ℝ))
  have hg : Integrable fun x : ℝ => 2 * (lap (fun s => (u s : ℂ)) x).re * Real.cos (x * 0) := by
    refine (hintu.const_mul 2).congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [mul_zero, Real.cos_zero, mul_one]
  have hle := norm_integral_le_of_norm_le hg (f := fun x : ℝ =>
      2 * (lap (fun s => (u s : ℂ)) x).re * Real.cos (x * η)) (Eventually.of_forall fun x => by
    beta_reduce
    rw [mul_zero, Real.cos_zero, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num) (hposu x))]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (hposu x)) (Real.abs_cos_le_one _))
  have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have e1 : (UcF k b kp σ Lp η).re = u η := by rw [hu, hUc]
  have e2 : (UcF k b kp σ Lp 0).re = u 0 := by rw [hu, hUc]
  rw [e1, e2, h, h0, abs_mul, abs_of_pos hπ]
  rw [Real.norm_eq_abs] at hle
  exact mul_le_mul_of_nonneg_left hle hπ.le

/-- **The tip value of the harmonic profile** from the exact resistance:
`k_p ζ₁² U(0)² = (k - b) (k_p/(k-b))² ξ₁²`. -/
theorem WHData.tip_value_sq (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) :
    kp * (UcF k b kp σ Lp 0).re ^ 2 * ζ₁ ^ 2 = (k - b) * (kp / (k - b)) ^ 2 * ξ₁ ^ 2 := by
  have e : b * (1 : ℝ) ^ 2 = b := by ring
  have W' : WHData k (b * (1 : ℝ) ^ 2) kp ξ₁ ζ₁ σ B Lp Lm := by rw [e]; exact W
  obtain ⟨c₀, A, φ, C, U1, U2, sol⟩ := W'.solution_re
  have kd := W'.kd
  have hres := sol.resistance (ζ₁ := ζ₁) kd.hkp.ne' (by have := kd.bond_root; linarith)
  rw [e] at hres
  rw [neg_sq, neg_sq] at hres
  linarith

/-- **The slope ahead of the tip.**  If the profile is at most `M` on `[-1, η + 1]`, the
slope at `η ≥ 0` differs from the slope at the tip by at most `(4k + k_p) M η / b`. -/
theorem WHData.U1cF_ahead_le (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) {M η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ t : ℝ, -1 ≤ t → t ≤ η + 1 → ‖UcF k b kp σ Lp t‖ ≤ M) :
    ‖U1cF k b kp σ Lp η - U1cF k b kp σ Lp 0‖ ≤ (4 * k + kp) * M / b * η := by
  have hk := W.kd.hk
  have hkp := W.kd.hkp
  have hb := W.kd.hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num) (by linarith))
  have hC0 : 0 ≤ (4 * k + kp) * M / b := by positivity
  have hder : ∀ t : ℝ, 0 < t → t ≤ η →
      ‖(k * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t + UcF k b kp σ Lp (t + -1))
        - kp * (if 0 < t then UcF k b kp σ Lp t else 0)) / b‖ ≤ (4 * k + kp) * M / b := by
    intro t ht0 ht
    rw [if_pos ht0, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    have h1 := hM (t + 1) (by linarith) (by linarith)
    have h2 := hM t (by linarith) (by linarith)
    have h3 := hM (t + -1) (by linarith) (by linarith)
    have n1 : ‖(k : ℂ) * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t
        + UcF k b kp σ Lp (t + -1))‖ ≤ k * (4 * M) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      have a1 := norm_add_le (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t)
        (UcF k b kp σ Lp (t + -1))
      have a2 := norm_sub_le (UcF k b kp σ Lp (t + 1)) (2 * UcF k b kp σ Lp t)
      have a3 : ‖2 * UcF k b kp σ Lp t‖ = 2 * ‖UcF k b kp σ Lp t‖ := by
        rw [norm_mul]; norm_num
      linarith
    have n2 : ‖(kp : ℂ) * UcF k b kp σ Lp t‖ ≤ kp * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
      exact mul_le_mul_of_nonneg_left h2 hkp.le
    have := norm_sub_le ((k : ℂ) * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t
        + UcF k b kp σ Lp (t + -1))) ((kp : ℂ) * UcF k b kp σ Lp t)
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont := W.U1cF_continuous (k := k) (b := b) (kp := kp) (σ := σ) (Lp := Lp)
  obtain ⟨d, hd0, hd⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  rcases eq_or_lt_of_le hη with h0 | h0
  · rw [← h0, sub_self, norm_zero]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (d / 2) η := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by linarith) h0
  have hδη : δ ≤ η := by rw [hδ]; exact min_le_right _ _
  have hδd : δ < d := by
    have : δ ≤ d / 2 := by rw [hδ]; exact min_le_left _ _
    linarith
  have hnear : ‖U1cF k b kp σ Lp δ - U1cF k b kp σ Lp 0‖ < ε := by
    have := hd (x := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδd)
    rwa [dist_eq_norm] at this
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc δ η)
    (f := U1cF k b kp σ Lp)
    (fun t ht => (W.U1cF_hasDerivAt (η := t) (ne_of_gt (lt_of_lt_of_le hδ0 ht.1))).hasDerivWithinAt)
    (fun t ht => hder t (by have := ht.1; linarith) ht.2) (convex_Icc δ η)
    (left_mem_Icc.mpr hδη) (right_mem_Icc.mpr hδη)
  have hmv2 : ‖U1cF k b kp σ Lp η - U1cF k b kp σ Lp δ‖ ≤ (4 * k + kp) * M / b * η := by
    refine hmv.trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  have e : U1cF k b kp σ Lp η - U1cF k b kp σ Lp 0
      = (U1cF k b kp σ Lp η - U1cF k b kp σ Lp δ)
        + (U1cF k b kp σ Lp δ - U1cF k b kp σ Lp 0) := by ring
  rw [e]
  have := norm_add_le (U1cF k b kp σ Lp η - U1cF k b kp σ Lp δ)
    (U1cF k b kp σ Lp δ - U1cF k b kp σ Lp 0)
  linarith

end LatticeFracture
