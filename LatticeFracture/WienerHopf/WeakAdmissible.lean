/-
# Admissibility of the steady lattice crack for weak pinning

For every crack speed between half the sound speed and the sound speed there is a threshold
`k_p⁰ > 0` such that for every substrate stiffness `0 < k_p < k_p⁰` and every snapping
stretch `r ≠ 0` the steady lattice crack exists and is admissible: the tip spring is at
stretch `|r|` and every spring ahead of the tip is strictly below it.

The proof combines: the explicit Wiener–Hopf data of `WeakProfile` (transform of the
profile ahead with nonnegative real part), the identification of that transform with the
transform of the constructed solution (`ProfileTransform`), and the positive-definiteness
argument of `PosDef` / `AdmissibleTransform`.
-/
import LatticeFracture.WienerHopf.WeakProfile
import LatticeFracture.WienerHopf.ProfileTransform
import LatticeFracture.WienerHopf.AdmissibleTransform
import LatticeFracture.WienerHopf.Existence

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The one-sided transform of the real part of a profile. -/
theorem lap_re {f : ℝ → ℂ} {C a : ℝ} (hc : Continuous f) (hb : ExpBdd f C a) (ha : a < 0)
    (x : ℝ) :
    (lap (fun s => ((f s).re : ℂ)) x).re = ((lap f x).re + (lap f ((-x : ℝ) : ℂ)).re) / 2 := by
  have hx : a < ((x : ℝ) : ℂ).im := by simpa using ha
  have hconj : lap (fun s => (starRingEnd ℂ) (f s)) x
      = (starRingEnd ℂ) (lap f ((-x : ℝ) : ℂ)) := by
    unfold lap
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, conj_I, conj_ofReal]
    push_cast; ring
  have hbc : ExpBdd (fun s => (starRingEnd ℂ) (f s)) C a := fun s hs => by
    rw [RCLike.norm_conj]; exact hb s hs
  have i1 := lap_integrableOn hc hb hx
  have i2 : IntegrableOn (fun s : ℝ => (starRingEnd ℂ) (f s) * cexp (I * x * s)) (Ioi 0) :=
    lap_integrableOn (f := fun s => (starRingEnd ℂ) (f s))
      (Complex.continuous_conj.comp hc) hbc hx
  have hsum : lap (fun s => ((f s).re : ℂ)) x
      = (lap f x + lap (fun s => (starRingEnd ℂ) (f s)) x) / 2 := by
    unfold lap
    beta_reduce
    rw [← integral_add i1 i2, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [Complex.re_eq_add_conj]; ring
  rw [hsum, hconj]
  simp

section

variable {k m kp w : ℝ}

set_option maxHeartbeats 1000000 in
/-- The real part of the constructed profile is a steady lattice crack; the profile is
named explicitly. -/
theorem WHData.solution_re {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) :
    ∃ (c₀ A φ C : ℝ) (U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w (-(UcF k (m * w ^ 2) kp σ Lp 0).re)
        (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C (σ / 4)
        (fun η => (UcF k (m * w ^ 2) kp σ Lp η).re) U1 U2 := by
  obtain ⟨α₁, β₁, β₂, Cw, hw⟩ := W.wake
  obtain ⟨Cd, hd⟩ := W.decay
  obtain ⟨c₀, A, φ, hrw⟩ := real_wake (-(kp / (k - m * w ^ 2))) ξ₁ α₁ β₁ β₂
  have hb0 : m * w ^ 2 ≠ 0 := W.kd.hb.ne'
  have hcancel : ∀ X : ℝ, m * w ^ 2 * (X / (m * w ^ 2)) = X := fun X => by
    rw [mul_comm, div_mul_cancel₀ X hb0]
  refine ⟨c₀, A, φ, max Cd Cw,
    fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re,
    fun η => (((k : ℂ) * (UcF k (m * w ^ 2) kp σ Lp (η + 1) - 2 * UcF k (m * w ^ 2) kp σ Lp η
        + UcF k (m * w ^ 2) kp σ Lp (η + -1))
      - (kp : ℂ) * (if 0 < η then UcF k (m * w ^ 2) kp σ Lp η else 0))
        / ((m * w ^ 2 : ℝ) : ℂ)).re, ?_⟩
  exact
    { crack :=
        { deriv := fun η => hasDerivAt_re (W.UcF_hasDerivAt η)
          deriv2 := fun η hη => hasDerivAt_re (W.U1cF_hasDerivAt hη)
          cont1 := Complex.continuous_re.comp W.U1cF_continuous
          free := fun η hη => by
            beta_reduce
            rw [if_neg (not_lt.mpr hη.le), Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp
          bonded := fun η hη => by
            beta_reduce
            rw [if_pos hη, Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp }
      δ_pos := by linarith [W.hσ]
      ahead := fun η _ => by
        obtain ⟨h1, h2⟩ := hd η
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))⟩
      behind := fun η hη => by
        obtain ⟨h1, h2⟩ := hw η hη
        obtain ⟨r1, r2⟩ := hrw η
        rw [← r1, ← r2, ← Complex.sub_re, ← Complex.sub_re]
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))⟩
      disp := by have := W.kd.free_root; linarith
      ξ₁_ne := W.kd.hξ.ne'
      tip := by simp }

set_option maxHeartbeats 1600000 in
/-- If the transform of the profile ahead has a nonnegative real part bounded by a Lorentzian
on the real axis, the steady crack built from the Wiener–Hopf data is admissible. -/
theorem WHData.admissible_of_Up_sign {ξ₁ ζ₁ σ B β Cu : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) (hβ : 0 < β)
    (hpos : ∀ x : ℝ, 0 ≤ (Up Lp x).re)
    (hbd : ∀ x : ℝ, (Up Lp x).re ≤ Cu / (x ^ 2 + β ^ 2)) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2 ∧ Admissible |r| U ∧
        0 < ε * r := by
  have hσ := W.hσ
  have kd := W.kd
  obtain ⟨c₀, A, φ, C, U1, U2, sol⟩ := W.solution_re
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, Uc = UcF k (m * w ^ 2) kp σ Lp := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun η => (Uc η).re := ⟨_, rfl⟩
  rw [← hUc] at sol
  have hsol : LatticeCrackSolution k m kp w (-u 0) (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C
      (σ / 4) u U1 U2 := by rw [hu]; exact sol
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
  -- the tip value is positive
  have hu0 : 0 ≤ u 0 := by
    have h := even_ext_inversion huc (by linarith : 0 < σ / 4)
      hub hintu (le_refl (0 : ℝ))
    rw [h]
    refine mul_nonneg (by positivity) (integral_nonneg fun x => ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) (hposu x))
      (by rw [mul_zero, Real.cos_zero]; norm_num)
  have hkb : 0 < k - m * w ^ 2 := by have := kd.hbk; linarith
  have hres := hsol.resistance (ζ₁ := ζ₁) kd.hkp.ne' (by have := kd.bond_root; linarith)
  have hune : u 0 ≠ 0 := by
    intro h0
    rw [h0] at hres
    have hq : 0 < kp / (k - m * w ^ 2) := div_pos kd.hkp hkb
    have hε : 0 < (-(kp / (k - m * w ^ 2))) ^ 2 := by rw [neg_sq]; exact pow_pos hq 2
    have hl : 0 < (k - m * w ^ 2) * (-(kp / (k - m * w ^ 2))) ^ 2 * ξ₁ ^ 2 :=
      mul_pos (mul_pos hkb hε) (pow_pos kd.hξ 2)
    have hz : kp * (-(0 : ℝ)) ^ 2 * ζ₁ ^ 2 = 0 := by simp
    linarith
  have hu0pos : 0 < u 0 := lt_of_le_of_ne hu0 (Ne.symm hune)
  have hs := hsol.smul (-r / u 0)
  have e : -r / u 0 * -u 0 = r := by field_simp
  rw [e] at hs
  refine ⟨_, _, _, _, _, _, _, _, _, hs, ?_, ?_⟩
  swap
  · have hr2 : 0 < r ^ 2 := by positivity
    have e' : -r / u 0 * -(kp / (k - m * w ^ 2)) * r = r ^ 2 * (kp / (k - m * w ^ 2)) / u 0 := by
      field_simp
    rw [e']
    exact div_pos (mul_pos hr2 (div_pos kd.hkp hkb)) hu0pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = r ^ 2 / u 0 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hfun : (fun s => ((-r * (-r / u 0 * u s) : ℝ) : ℂ)) = fun s => (κ : ℂ) * (u s : ℂ) := by
    funext s
    rw [hκ]; push_cast; field_simp
  have hlapκ : ∀ x : ℝ, (lap (fun s => ((-r * (-r / u 0 * u s) : ℝ) : ℂ)) x).re
      = κ * (lap (fun s => (u s : ℂ)) x).re := by
    intro x
    rw [hfun]
    have : lap (fun s => (κ : ℂ) * (u s : ℂ)) x = (κ : ℂ) * lap (fun s => (u s : ℂ)) x := by
      unfold lap
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      beta_reduce; ring
    rw [this, Complex.re_ofReal_mul]
  refine hs.admissible_of_transform hr (fun x => ?_) ?_
  · rw [hlapκ]; exact mul_nonneg hκ0 (hposu x)
  · have hf2 : (fun x : ℝ => (lap (fun s => ((-r * (-r / u 0 * u s) : ℝ) : ℂ)) x).re)
        = fun x : ℝ => κ * (lap (fun s => (u s : ℂ)) x).re := funext hlapκ
    rw [hf2]
    exact hintu.const_mul κ

/-- Admissibility from positivity of the transform of the profile ahead of the tip. -/
theorem WHData.admissible_of_Up {ξ₁ ζ₁ σ B β Cu : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) (hβ : 0 < β)
    (hpos : ∀ x : ℝ, 0 ≤ (Up Lp x).re)
    (hbd : ∀ x : ℝ, (Up Lp x).re ≤ Cu / (x ^ 2 + β ^ 2)) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2 ∧ Admissible |r| U := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2, -⟩ := W.admissible_of_Up_sign hβ hpos hbd hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2⟩

/-- **Admissibility for weak pinning.**  For every crack speed between half the sound speed
and the sound speed there is `k_p⁰ > 0` such that for every `0 < k_p < k_p⁰` and every
snapping stretch `r ≠ 0` the lattice has a steady crack whose tip spring is at stretch `|r|`
and whose springs ahead of the tip are all strictly below `|r|`. -/
theorem steady_crack_admissible (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k) :
    ∃ kp₀ : ℝ, 0 < kp₀ ∧ ∀ kp : ℝ, 0 < kp → kp < kp₀ → ∀ r : ℝ, r ≠ 0 →
      ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
          Admissible |r| U := by
  have h₀ := kernelData_of_speed (kp := 1) hk hlo hhi one_pos
  have hb := h₀.hb
  obtain ⟨A, kp₂, hA, hkp₂, hW⟩ := h₀.exists_weakData
  obtain ⟨σ₀, c, kp₃, hσ₀, hσ₀h, hc, hkp₃, hlog⟩ := h₀.weak_log hA
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = c / 2 + c / (2 * σ₀) + (1 / (m * w ^ 2) + A) := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  refine ⟨min (min kp₂ kp₃) (min (σ₀ / c) (1 / (8 * k * c₃ ^ 2))), by positivity,
    fun kp hkp hlt r hr => ?_⟩
  have l1 : kp < kp₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : kp < kp₃ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : kp < σ₀ / c := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : kp < 1 / (8 * k * c₃ ^ 2) := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨β, Wd, hβlow⟩ := hW kp _ kd l1
  have hβ := Wd.hβ
  have S : WeakStrip k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β A
      σ₀ c := ⟨Wd, hσ₀, hσ₀h, hc, hlog kp _ β Wd l2⟩
  obtain ⟨σ, B, Lm, WH⟩ := S.whData
  have h1 : c * kp / σ₀ ≤ 1 := by
    rw [lt_div_iff₀ hc] at l3
    rw [div_le_one hσ₀]; linarith
  have h2 : c₃ * kp ≤ β / 2 := by
    rw [lt_div_iff₀ (by positivity)] at l4
    by_contra hcon
    push Not at hcon
    have h3 : β ^ 2 < (2 * (c₃ * kp)) ^ 2 := by
      have : 0 < 2 * (c₃ * kp) := by positivity
      nlinarith
    have h4 : (2 * (c₃ * kp)) ^ 2 * (2 * k) = kp * (kp * (8 * k * c₃ ^ 2)) := by ring
    have h5 : kp * (kp * (8 * k * c₃ ^ 2)) < kp * 1 := mul_lt_mul_of_pos_left l4 hkp
    nlinarith
  rw [hc₃] at h2
  have hre := S.Up_re h1 h2
  exact WH.admissible_of_Up hβ (fun x => (hre x).1) (fun x => (hre x).2) hr

open Classical in
/-- **The steady crack of the snapping lattice, for weak pinning.**  For `0 < k_p < k_p⁰` and
`r ≠ 0` there is a travelling wave `u_x(t) = U(x - w t)` that solves Newton's equations of
the chain whose substrate springs snap irreversibly at stretch `|r|` (each spring acts
exactly as long as it has never reached `|r|`), and its energy release per bond is the
explicit lattice resistance. -/
theorem weak_pinning_snapping_crack (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hw : 0 < w) :
    ∃ kp₀ : ℝ, 0 < kp₀ ∧ ∀ kp : ℝ, 0 < kp → kp < kp₀ → ∀ r : ℝ, r ≠ 0 →
      ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U ∧
        (k - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k m kp w r ∧
        ∀ x t : ℝ, x - w * t ≠ 0 →
          HasDerivAt (fun τ => U (x - w * τ)) (-w * U1 (x - w * t)) t ∧
          HasDerivAt (fun τ => -w * U1 (x - w * τ)) (w ^ 2 * U2 (x - w * t)) t ∧
          m * (w ^ 2 * U2 (x - w * t))
            = k * (U (x + 1 - w * t) - 2 * U (x - w * t) + U (x - 1 - w * t))
              - (if Intact |r| (fun τ => U (x - w * τ)) t then kp else 0) * U (x - w * t) := by
  obtain ⟨kp₀, hkp₀, h⟩ := steady_crack_admissible (k := k) (m := m) (w := w) hk hlo hhi
  refine ⟨kp₀, hkp₀, fun kp hkp hlt r hr => ?_⟩
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, adm⟩ := h kp hkp hlt r hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, adm,
    lattice_resistance_explicit hk hlo hhi hkp sol,
    fun x t hne => sol.crack.snapping_solution adm hw x t hne⟩

end

end LatticeFracture
