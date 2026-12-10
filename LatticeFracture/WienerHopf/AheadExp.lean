/-
# The harmonic profile ahead of the tip is close to one exponential

If the transform of the profile on the real axis is within a Lorentzian `K/(x² + β²)` of the
transform `C β/(x² + β²)` of `C e^{-β η}`, the profile is within `K/β` of `C e^{-β η}` at every
point ahead of the tip (`WHData.re_UcF_ahead_exp`).  For glue `k/10` the kernel factor is
within `0.079` of one, which gives `SupKData.ahead_exp`.
-/
import LatticeFracture.WienerHopf.AheadBound
import LatticeFracture.WienerHopf.SupAhead
import LatticeFracture.WienerHopf.SoftMu

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lorentz_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    1 / (x ^ 2 + β ^ 2) ≤ (1 + 1 / β ^ 2) / (1 + x ^ 2) := by
  have hD : 0 < x ^ 2 + β ^ 2 := by positivity
  rw [div_le_div_iff₀ hD (by positivity)]
  have hb1 : 1 / β ^ 2 * β ^ 2 = 1 := by field_simp
  have ht : 0 ≤ 1 / β ^ 2 := by positivity
  nlinarith [mul_nonneg ht (sq_nonneg x), sq_nonneg β]

theorem lorentz_continuous (β : ℝ) (hβ : 0 < β) :
    Continuous fun x : ℝ => 1 / (x ^ 2 + β ^ 2) :=
  Continuous.div continuous_const ((continuous_pow 2).add continuous_const)
    (fun x => by have : 0 < x ^ 2 + β ^ 2 := by positivity
                 exact this.ne')

theorem integrable_lorentz {β : ℝ} (hβ : 0 < β) :
    Integrable fun x : ℝ => 1 / (x ^ 2 + β ^ 2) := by
  refine (integrable_bound_inv (1 + 1 / β ^ 2)).mono'
    (lorentz_continuous β hβ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact lorentz_le hβ x

theorem integral_lorentz {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, 1 / (x ^ 2 + β ^ 2) = Real.pi / β := by
  have e : (fun x : ℝ => 1 / (x ^ 2 + β ^ 2))
      = fun x => (1 / β ^ 2) * (fun y : ℝ => (1 + y ^ 2)⁻¹) (x / β) := by
    funext x
    have h1 : (0 : ℝ) < x ^ 2 + β ^ 2 := by positivity
    have h2 : 1 + (x / β) ^ 2 = (x ^ 2 + β ^ 2) / β ^ 2 := by field_simp; ring
    beta_reduce
    rw [h2, inv_div]
    field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) β,
    integral_univ_inv_one_add_sq, abs_of_pos hβ, smul_eq_mul]
  field_simp

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

theorem lap_exp_re {β : ℝ} (hβ : 0 < β) (C x : ℝ) :
    (lap (fun s => ((C * Real.exp (-β * s) : ℝ) : ℂ)) x).re = C * β * (1 / (x ^ 2 + β ^ 2)) := by
  have hl := lap_uM hβ (ξ := (x : ℂ)) (by simp only [ofReal_im]; linarith)
  have e : lap (fun s => ((C * Real.exp (-β * s) : ℝ) : ℂ)) x
      = (2 * β * C : ℂ) * lap (fun s => (uM β s : ℂ)) x := by
    unfold lap
    rw [← integral_const_mul]
    congr 1
    funext s
    unfold uM
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast
    field_simp
  have hne : (x : ℂ) + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hβ.ne' this
  have e2 : (2 * β * C : ℂ) * (1 / (2 * (β : ℂ)) * (I / (x + β * I)))
      = (C : ℂ) * (I / (x + β * I)) := by
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    field_simp
  rw [e, hl, e2, Complex.re_ofReal_mul]
  have e3 : (I / ((x : ℂ) + β * I)).re = β / (x ^ 2 + β ^ 2) := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  rw [e3]
  ring

/-- **Ahead of the tip the profile is close to an exponential** whose transform is close to
the transform of the profile. -/
theorem WHData.re_UcF_ahead_exp (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) {β C K : ℝ} (hβ : 0 < β)
    (hbd : ∀ x : ℝ, |(Up Lp x).re - C * β * (1 / (x ^ 2 + β ^ 2))| ≤ K * (1 / (x ^ 2 + β ^ 2)))
    {η : ℝ} (hη : 0 ≤ η) :
    |(UcF k b kp σ Lp η).re - C * Real.exp (-β * η)| ≤ K / β := by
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
  obtain ⟨Lz, hLz⟩ : ∃ Lz : ℝ → ℝ, Lz = fun x => 1 / (x ^ 2 + β ^ 2) := ⟨_, rfl⟩
  have hLzc : Continuous Lz := by rw [hLz]; exact lorentz_continuous β hβ
  have hLzi : Integrable Lz := by rw [hLz]; exact integrable_lorentz hβ
  have hLz0 : ∀ x, 0 ≤ Lz x := fun x => by rw [hLz]; positivity
  have hLzn : ∀ x, Lz (-x) = Lz x := fun x => by rw [hLz]; simp
  have hbd' : ∀ x : ℝ, |(Up Lp x).re - C * β * Lz x| ≤ K * Lz x := fun x => by
    rw [hLz]; exact hbd x
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x : ℝ => ((Up Lp x).re + (Up Lp ((-x : ℝ) : ℂ)).re) / 2 :=
    ⟨_, rfl⟩
  have hlap : ∀ x : ℝ, (lap (fun s => (u s : ℂ)) x).re = F x := by
    intro x
    rw [hu, hF]
    have := lap_re hUcc eb (by linarith) x
    rw [hUc, W.lap_UcF_real x, W.lap_UcF_real (-x)] at this
    rw [hUc]; exact this
  have hUpc : Continuous fun x : ℝ => (Up Lp x).re := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    have h1 : ContinuousAt (Up Lp) (x : ℂ) :=
      (W.Up_differentiableAt (by simp only [ofReal_im]; linarith)).continuousAt
    exact ContinuousAt.comp (g := Up Lp) h1 continuous_ofReal.continuousAt
  have hFc : Continuous F := by
    rw [hF]; exact (hUpc.add (hUpc.comp continuous_neg)).div_const 2
  have hFb : ∀ x, |F x - C * β * Lz x| ≤ K * Lz x := by
    intro x
    have h1 := abs_le.mp (hbd' x)
    have h2 := abs_le.mp (hbd' (-x))
    rw [hLzn] at h2
    rw [hF, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hFi : Integrable F := by
    refine (hLzi.const_mul (|C * β| + K)).mono' hFc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hFb x
    have h2 : |F x| ≤ |F x - C * β * Lz x| + |C * β * Lz x| := by
      have := abs_add_le (F x - C * β * Lz x) (C * β * Lz x)
      simpa using this
    rw [abs_mul (C * β), abs_of_nonneg (hLz0 x)] at h2
    linarith
  have hintu : Integrable fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re := by
    have : (fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re) = F := funext hlap
    rw [this]; exact hFi
  have h := even_ext_inversion huc (by linarith : 0 < σ / 4) hub hintu hη
  simp only [hlap] at h
  -- the exponential
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun s => C * Real.exp (-β * s) := ⟨_, rfl⟩
  have hvc : Continuous v := by rw [hv]; fun_prop
  have hvb : ∀ s, 0 ≤ s → |v s| ≤ |C| * Real.exp (-β * s) := fun s _ => by
    rw [hv, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlv : ∀ x : ℝ, (lap (fun s => (v s : ℂ)) x).re = C * β * Lz x := fun x => by
    rw [hv, hLz]; exact lap_exp_re hβ C x
  have hintv : Integrable fun x : ℝ => (lap (fun s => (v s : ℂ)) x).re := by
    have : (fun x : ℝ => (lap (fun s => (v s : ℂ)) x).re) = fun x => C * β * Lz x := funext hlv
    rw [this]; exact hLzi.const_mul _
  have h2 := even_ext_inversion hvc hβ hvb hintv hη
  simp only [hlv] at h2
  have i1 : Integrable fun x : ℝ => 2 * F x * Real.cos (x * η) := by
    refine ((hFi.const_mul 2).norm).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have i2 : Integrable fun x : ℝ => 2 * (C * β * Lz x) * Real.cos (x * η) := by
    refine (((hLzi.const_mul (C * β)).const_mul 2).norm).mono' (by fun_prop)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hle := norm_integral_le_of_norm_le ((hLzi.const_mul K).const_mul 2)
    (f := fun x : ℝ => 2 * F x * Real.cos (x * η) - 2 * (C * β * Lz x) * Real.cos (x * η))
    (Eventually.of_forall fun x => by
      have e : 2 * F x * Real.cos (x * η) - 2 * (C * β * Lz x) * Real.cos (x * η)
          = 2 * (F x - C * β * Lz x) * Real.cos (x * η) := by ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h1 := hFb x
      have h3 := Real.abs_cos_le_one (x * η)
      have h4 : |F x - C * β * Lz x| * |Real.cos (x * η)| ≤ K * Lz x * 1 :=
        mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
      linarith)
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at hle
  have hint : ∫ x : ℝ, Lz x = Real.pi / β := by rw [hLz]; exact integral_lorentz hβ
  rw [hint, Real.norm_eq_abs] at hle
  have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have e1 : (UcF k b kp σ Lp η).re = u η := by rw [hu, hUc]
  have e2 : C * Real.exp (-β * η) = v η := by rw [hv]
  rw [e1, e2, h, h2, ← mul_sub, abs_mul, abs_of_pos hπ]
  have := mul_le_mul_of_nonneg_left hle hπ.le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **Glue `k/10`: the harmonic profile ahead of the tip is within
`e^P (0.3108 + 0.0853 β)` of `β e^P e^{-β η}`**, where `P` is the value of the logarithm of the
kernel factor at zero (`|P| ≤ 0.079`). -/
theorem SupKData.ahead_exp {β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β) {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {η : ℝ} (hη : 0 ≤ η) :
    |(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        - β * Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re * Real.exp (-β * η)|
      ≤ Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re * (0.3108 + 0.0853 * β) := by
  have hβ := S.hβ
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0 := ⟨_, rfl⟩
  have hPim : P.im = 0 := by rw [hP]; exact S.lap_zero_im
  rw [← hP]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp P.re := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hPg : cexp P = (g : ℂ) := by
    rw [hg, Complex.ofReal_exp]
    congr 1
    exact Complex.ext rfl (by simp [hPim])
  have key := W.re_UcF_ahead_exp (β := β) (C := β * g) (K := β * g * (0.3108 + 0.0853 * β)) hβ
    (fun x => ?_) hη
  · refine key.trans (le_of_eq ?_)
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = lap (lamF (wS k b kp ξ₁ ζ₁ β)) x := ⟨_, rfl⟩
  have hQn : ‖Q‖ ≤ 0.079 := by rw [hQ]; exact S.lap_le (ξ := (x : ℂ)) (by simp)
  have hxQ : ‖(x : ℂ) * Q‖ ≤ 0.288 := by rw [hQ]; exact S.mul_lap_le x
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = cexp (-Q) - 1 := ⟨_, rfl⟩
  have hE1 : ‖E‖ ≤ ‖Q‖ + ‖Q‖ ^ 2 := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -Q) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h1
    have h2 : E = (cexp (-Q) - 1 - -Q) + -Q := by rw [hE]; ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]; linarith
  have hEn : ‖E‖ ≤ 0.0853 := by nlinarith [norm_nonneg Q]
  have hxE : ‖(x : ℂ) * E‖ ≤ 0.3108 := by
    rw [norm_mul]
    have h1 : ‖(x : ℂ)‖ * ‖E‖ ≤ ‖(x : ℂ)‖ * (‖Q‖ + ‖Q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
    rw [norm_mul] at hxQ
    nlinarith [norm_nonneg Q, norm_nonneg (x : ℂ), mul_nonneg (norm_nonneg (x : ℂ)) (norm_nonneg Q)]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = x ^ 2 + β ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hne : (x : ℂ) + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hβ.ne' this
  have hprod : ((x : ℂ) + β * I) * ((x : ℂ) - β * I) = (D : ℂ) := by
    rw [hD]; push_cast; linear_combination (-(β : ℂ) ^ 2) * I_sq
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hUp : Up (LpS k b kp ξ₁ ζ₁ β) x
      = ((g / D : ℝ) : ℂ) * (((β : ℂ) ^ 2 + I * (β * x)) * (1 + E)) := by
    rw [S.Up_real x, ← hP, ← hQ, sub_eq_add_neg, Complex.exp_add, hPg, hE]
    have hI : I * (β : ℂ) * ((x : ℂ) - β * I) = (β : ℂ) ^ 2 + I * (β * x) := by
      linear_combination (-(β : ℂ) ^ 2) * I_sq
    push_cast
    rw [div_eq_iff hne, ← hI]
    have e1 : (g : ℂ) / D * (I * β * (x - β * I) * (1 + (cexp (-Q) - 1))) * (x + β * I)
        = (g : ℂ) / D * (I * β * cexp (-Q)) * ((x + β * I) * (x - β * I)) := by ring
    rw [e1, hprod]
    field_simp
  have hre : (Up (LpS k b kp ξ₁ ζ₁ β) x).re
      = g / D * (β ^ 2 + β ^ 2 * E.re - β * ((x : ℂ) * E).im) := by
    rw [hUp, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.mul_im, Complex.add_im,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have e2 : ((β : ℂ) ^ 2).re = β ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have e3 : ((β : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [e2, e3]
    ring
  have hr := Complex.abs_re_le_norm E
  have hi := Complex.abs_im_le_norm ((x : ℂ) * E)
  rw [hre, ← hD]
  have e4 : g / D * (β ^ 2 + β ^ 2 * E.re - β * ((x : ℂ) * E).im) - β * g * β * (1 / D)
      = g / D * (β ^ 2 * E.re - β * ((x : ℂ) * E).im) := by field_simp; ring
  rw [e4, abs_mul, abs_of_pos (div_pos hg0 hD0)]
  have h5 : |β ^ 2 * E.re - β * ((x : ℂ) * E).im| ≤ β * (0.3108 + 0.0853 * β) := by
    have a1 : |β ^ 2 * E.re| ≤ β ^ 2 * 0.0853 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < β ^ 2)]
      exact mul_le_mul_of_nonneg_left (hr.trans hEn) (by positivity)
    have a2 : |β * ((x : ℂ) * E).im| ≤ β * 0.3108 := by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left (hi.trans hxE) hβ.le
    have := abs_sub (β ^ 2 * E.re) (β * ((x : ℂ) * E).im)
    nlinarith
  have := mul_le_mul_of_nonneg_left h5 (div_pos hg0 hD0).le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- The exponent of `SupKData.ahead_exp` is small. -/
theorem SupKData.ahead_P {β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β) :
    |(lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re| ≤ 0.079 :=
  (Complex.abs_re_le_norm _).trans (S.lap_le (ξ := 0) (by simp))

end LatticeFracture
