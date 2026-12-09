/-
# Weak pinning: the plus factor of the reduced kernel

For small `k_p` the logarithm `ℓ = log E` of the reduced kernel is of order `k_p` on a fixed
strip.  Its plus part `ℓ₊ = lap (lamF ℓ)` then satisfies, on the real axis,

* `‖ℓ₊ x‖ ≤ c k_p`,
* `ℓ₊ 0` is real,
* `‖x ℓ₊ x‖ ≤ c k_p`.

The last bound uses the expansion `ℓ = -a/(ξ²+1) + O(k_p/ξ³)` and the explicit splitting of
`1/(ξ²+1)`.
-/
import LatticeFracture.WienerHopf.WeakKernel
import LatticeFracture.WienerHopf.Factor
import LatticeFracture.WienerHopf.WakeInv
import LatticeFracture.WienerHopf.PosDef

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β A : ℝ}

theorem cosh_sub_one_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h1 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)
  have h2 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg]))
  have h2' := h2.2
  rw [neg_sq] at h2'
  rw [Real.cosh_eq]
  linarith [h1.2]

/-- For small `k_p` the weak-pinning data exist, with a bound `A` that does not depend on
`k_p`, and `β` is at least of order `√k_p`. -/
theorem KernelData.exists_weakData {kp₀ ζ₀ : ℝ} (h₀ : KernelData k b kp₀ ξ₁ ζ₀) :
    ∃ A kp₂ : ℝ, 0 ≤ A ∧ 0 < kp₂ ∧ ∀ kp ζ₁ : ℝ, KernelData k b kp ξ₁ ζ₁ → kp < kp₂ →
      ∃ β : ℝ, WeakData k b kp ξ₁ ζ₁ β A ∧ kp ≤ 2 * k * β ^ 2 := by
  have hk := h₀.hk
  have hb := h₀.hb
  have hbk := h₀.hbk
  have hξ := h₀.hξ
  have hkb : 0 < k - b := by linarith
  obtain ⟨c, kp₁, hc, hkp₁, hz⟩ := zeta_close hξ h₀.free_neg h₀.free_root h₀.free_deriv
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = c * (2 * ξ₁ + 1) + (1 + (ξ₁ + 1) ^ 2) / (k - b) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨A, min (min kp₁ (k - b)) (1 / A), hA0.le, by positivity, fun kp ζ₁ h hlt => ?_⟩
  have hkp := h.hkp
  have h1 : kp < kp₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : kp < k - b := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : kp < 1 / A := hlt.trans_le (min_le_right _ _)
  obtain ⟨hζ1, hζ2, hζ3⟩ := hz kp ζ₁ h h1
  obtain ⟨β, hβ, hβ2, hroot⟩ := exists_beta hk hbk hkp
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = kp / (k - b) := ⟨_, rfl⟩
  rw [← hD] at hβ2
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD1 : D ≤ 1 := by rw [hD, div_le_one hkb]; exact h2.le
  have hβ1 : β ≤ 1 := by nlinarith
  have hAkp : A * kp = c * kp * (2 * ξ₁ + 1) + D + (ξ₁ + 1) ^ 2 * D := by
    rw [hA, hD]; ring
  have e1 : ζ₁ ^ 2 - ξ₁ ^ 2 = (ζ₁ - ξ₁) * (ζ₁ + ξ₁) := by ring
  have e2 : 0 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 := by
    rw [e1]; exact mul_nonneg (by linarith) (by linarith)
  have e3 : ζ₁ ^ 2 - ξ₁ ^ 2 ≤ c * kp * (2 * ξ₁ + 1) := by
    rw [e1]; exact mul_le_mul hζ3 (by linarith) (by linarith) (by positivity)
  have e4 : 0 ≤ (ξ₁ + 1) ^ 2 * D := by positivity
  have e5 : 0 ≤ c * kp * (2 * ξ₁ + 1) := by positivity
  refine ⟨β, ⟨h, hβ, hβ1, hroot, hζ2, hA0.le, ?_, ?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hA0] at h3; linarith
  · rw [abs_le, hAkp]
    constructor <;> nlinarith [sq_nonneg β]
  · rw [hAkp]
    have : ζ₁ ^ 2 * β ^ 2 ≤ (ξ₁ + 1) ^ 2 * D :=
      mul_le_mul (pow_le_pow_left₀ h.hζ.le hζ2 2) hβ2 (sq_nonneg β) (by positivity)
    linarith
  · have := cosh_sub_one_le_sq (x := β) (by rw [abs_of_pos hβ]; exact hβ1)
    have h4 : 2 * k * (Real.cosh β - 1) ≤ 2 * k * β ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [sq_nonneg β]

/-! ### Evenness and reality of the reduced kernel -/

theorem even_of_factor {F f p : ℂ → ℂ} (hF : Continuous F) (hf : ∀ ξ, f (-ξ) = f ξ)
    (hp : ∀ ξ, p (-ξ) = p ξ) (h : ∀ ξ, f ξ = p ξ * F ξ) {t : Set ℂ} (ht : t.Finite)
    (hpt : ∀ ξ, p ξ = 0 → ξ ∈ t) : ∀ ξ, F (-ξ) = F ξ := by
  have hcl : IsClosed {ξ : ℂ | F (-ξ) = F ξ} := isClosed_eq (hF.comp continuous_neg) hF
  have hd : Dense ((univ : Set ℂ) \ t) := dense_univ.sdiff_finite ht
  have hsub : (univ : Set ℂ) \ t ⊆ {ξ : ℂ | F (-ξ) = F ξ} := by
    intro ξ hξ
    have hne : p ξ ≠ 0 := fun h0 => hξ.2 (hpt ξ h0)
    have := h (-ξ)
    rw [hf, hp, h ξ] at this
    exact (mul_left_cancel₀ hne this).symm
  intro ξ
  exact hcl.closure_subset_iff.mpr hsub (hd ξ)

theorem sq_eq_cases {ξ a : ℂ} (h : ξ ^ 2 - a ^ 2 = 0) : ξ = a ∨ ξ = -a := by
  have hfac : (ξ - a) * (ξ + a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

theorem KernelData.H4_neg (h : KernelData k b kp ξ₁ ζ₁) (ξ : ℂ) :
    H4 k b ξ₁ (-ξ) = H4 k b ξ₁ ξ := by
  refine even_of_factor (p := fun ξ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))
    h.H4_differentiable.continuous (hC_neg k b) (fun ξ => by ring) h.hC_factor
    (t := {0, (ξ₁ : ℂ), -(ξ₁ : ℂ)}) (by simp) (fun ξ h0 => ?_) ξ
  rcases mul_eq_zero.mp h0 with h1 | h1
  · have : ξ = 0 := by simpa using h1
    simp [this]
  · rcases sq_eq_cases h1 with h2 | h2 <;> simp [h2]

theorem WeakData.G3_neg (W : WeakData k b kp ξ₁ ζ₁ β A) (ξ : ℂ) :
    G3 k b kp ζ₁ β (-ξ) = G3 k b kp ζ₁ β ξ := by
  refine even_of_factor (f := gC k b kp)
    (p := fun ξ => (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ ^ 2 + (β : ℂ) ^ 2))
    W.G3_factor.1.continuous (fun ξ => by unfold gC; rw [hC_neg]) (fun ξ => by ring)
    (fun ξ => by rw [W.kd.gC_factor, W.G3_factor.2]; ring)
    (t := {(ζ₁ : ℂ), -(ζ₁ : ℂ), (β : ℂ) * I, -((β : ℂ) * I)}) (by simp) (fun ξ h0 => ?_) ξ
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases sq_eq_cases h1 with h2 | h2 <;> simp [h2]
  · have h1' : ξ ^ 2 - ((β : ℂ) * I) ^ 2 = 0 := by
      rw [mul_pow, I_sq]; linear_combination h1
    rcases sq_eq_cases h1' with h2 | h2 <;> simp [h2]

theorem WeakData.Efun_neg (W : WeakData k b kp ξ₁ ζ₁ β A) (ξ : ℂ) :
    Ered k b kp ξ₁ ζ₁ β (-ξ) = Ered k b kp ξ₁ ζ₁ β ξ := by
  unfold Ered; rw [W.G3_neg, W.kd.H4_neg]

theorem WeakData.Efun_real (W : WeakData k b kp ξ₁ ζ₁ β A) (x : ℝ) :
    ∃ v : ℝ, 0 < v ∧ Ered k b kp ξ₁ ζ₁ β (x : ℂ) = (v : ℂ) := by
  obtain ⟨v₁, hv₁, e₁⟩ := W.kd.H4_real x
  obtain ⟨v₂, hv₂, e₂⟩ := W.kd.G2_real x
  have hfac := W.G3_factor.2 (x : ℂ)
  have hpos : 0 < x ^ 2 + β ^ 2 := by have := W.hβ; positivity
  have e₃ : G3 k b kp ζ₁ β (x : ℂ) = ((v₂ / (x ^ 2 + β ^ 2) : ℝ) : ℂ) := by
    have hne : ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [e₂] at hfac
    push_cast
    rw [eq_div_iff hne, mul_comm]; exact hfac.symm
  refine ⟨v₂ / (x ^ 2 + β ^ 2) / v₁,
    div_pos_of_neg_of_neg (div_neg_of_neg_of_pos hv₂ hpos) hv₁, ?_⟩
  unfold Ered; rw [e₃, e₁]; push_cast; rfl

/-! ### The splitting of `1/(ξ²+1)` -/

/-- `e^{-s}/2`. -/
noncomputable def u0 (s : ℝ) : ℝ := Real.exp (-s) / 2

theorem lap_u0 {ξ : ℂ} (hξ : -1 < ξ.im) :
    lap (fun s => (u0 s : ℂ)) ξ = 1 / 2 * (I / (ξ + I)) := by
  unfold lap
  have e : ∀ s : ℝ, (u0 s : ℂ) * cexp (I * ξ * s) = 1 / 2 * cexp (I * (ξ + I) * s) := by
    intro s
    unfold u0
    have : I * (ξ + I) * s = -(s : ℂ) + I * ξ * s := by linear_combination (s : ℂ) * I_mul_I
    rw [this, Complex.exp_add]; push_cast; ring
  simp only [e]
  rw [integral_const_mul, integral_cexp_Ioi (by simp; linarith)]

theorem u0_bdd : ∀ s, 0 ≤ s → |u0 s| ≤ 1 / 2 * Real.exp (-1 * s) := by
  intro s _
  unfold u0
  rw [abs_of_nonneg (by positivity)]
  apply le_of_eq; ring_nf

theorem u0_continuous : Continuous u0 := by unfold u0; fun_prop

/-- The inverse transform of `1/(x²+1)` is `e^{-|s|}/2`. -/
theorem lamF_lorentz (s : ℝ) :
    lamF (fun ξ => 1 / (ξ ^ 2 + 1)) s = (u0 |s| : ℂ) := by
  have hF : ∀ x : ℝ, (1 / ((x : ℂ) ^ 2 + 1)) = ∫ s : ℝ, (u0 |s| : ℂ) * cexp (I * x * s) := by
    intro x
    rw [even_ext_transform u0_continuous one_pos u0_bdd x, lap_u0 (by simp)]
    have hne : ((x : ℂ) + I) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
    have hx : ((x : ℂ) ^ 2 + 1) ≠ 0 := by
      have : (0 : ℝ) < x ^ 2 + 1 := by positivity
      exact_mod_cast this.ne'
    have e0 : I / ((x : ℂ) + I) = (1 + x * I) / ((x : ℂ) ^ 2 + 1) := by
      rw [div_eq_div_iff hne hx]; linear_combination (-(x : ℂ)) * I_mul_I
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (x ^ 2 + 1) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x / (x ^ 2 + 1) := ⟨_, rfl⟩
    have e1 : (1 + (x : ℂ) * I) / ((x : ℂ) ^ 2 + 1) = (a : ℂ) + (c : ℂ) * I := by
      rw [ha, hc]; push_cast; field_simp
    have hre : (1 / 2 * (I / ((x : ℂ) + I))).re = 1 / 2 * a := by
      rw [e0, e1]; simp
    rw [hre, ha]; push_cast; field_simp
  have hFi : Integrable fun x : ℝ => (1 / ((x : ℂ) ^ 2 + 1)) := by
    have h1 : Integrable fun x : ℝ => ((1 / (1 + x ^ 2) : ℝ) : ℂ) :=
      (integrable_bound_inv 1).ofReal
    refine h1.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; push_cast; ring
  have hinv := fourier_inversion' (f := fun s : ℝ => (u0 |s| : ℂ))
    (F := fun x : ℝ => (1 / ((x : ℂ) ^ 2 + 1)))
    (continuous_ofReal.comp (u0_continuous.comp continuous_abs))
    (integrable_even_ext u0_continuous one_pos u0_bdd) hF hFi s
  rw [hinv]; rfl

/-! ### The logarithm of the reduced kernel and its plus part -/

/-- The logarithm of the reduced kernel. -/
noncomputable def ellF (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ := Complex.log (Ered k b kp ξ₁ ζ₁ β ξ)

/-- `ℓ + a/(ξ²+1)`, which decays like `1/ξ³`. -/
noncomputable def psiF (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ :=
  ellF k b kp ξ₁ ζ₁ β ξ + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)

/-- `ξ (ℓ + a/(ξ²+1))`. -/
noncomputable def mF (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ := ξ * psiF k b kp ξ₁ ζ₁ β ξ

/-- The estimates of `KernelData.weak_log` on a strip, packaged. -/
structure WeakStrip (k b kp ξ₁ ζ₁ β A σ₀ c : ℝ) : Prop where
  W : WeakData k b kp ξ₁ ζ₁ β A
  hσ : 0 < σ₀
  hσh : σ₀ ≤ 1 / 2
  hc : 0 < c
  strip : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → H4 k b ξ₁ ξ ≠ 0 ∧ Ered k b kp ξ₁ ζ₁ β ξ ∈ slitPlane ∧
    ‖ellF k b kp ξ₁ ζ₁ β ξ‖ ≤ c * kp / (1 + ξ.re ^ 2) ∧
    ‖mF k b kp ξ₁ ζ₁ β ξ‖ ≤ c * kp / (1 + ξ.re ^ 2)

theorem WeakData.ell_conj (W : WeakData k b kp ξ₁ ζ₁ β A) (x : ℝ) :
    (starRingEnd ℂ) (ellF k b kp ξ₁ ζ₁ β (x : ℂ)) = ellF k b kp ξ₁ ζ₁ β (x : ℂ) := by
  obtain ⟨v, hv, e⟩ := W.Efun_real x
  unfold ellF
  rw [e, ← Complex.ofReal_log hv.le, conj_ofReal]

theorem WeakData.ell_neg (W : WeakData k b kp ξ₁ ζ₁ β A) (ξ : ℂ) :
    ellF k b kp ξ₁ ζ₁ β (-ξ) = ellF k b kp ξ₁ ζ₁ β ξ := by
  unfold ellF; rw [W.Efun_neg]

theorem lamF_conj {ℓ : ℂ → ℂ} (hr : ∀ x : ℝ, (starRingEnd ℂ) (ℓ x) = ℓ x)
    (he : ∀ ξ : ℂ, ℓ (-ξ) = ℓ ξ) (s : ℝ) : (starRingEnd ℂ) (lamF ℓ s) = lamF ℓ s := by
  unfold lamF
  rw [map_mul, ← integral_conj]
  have h1 : (starRingEnd ℂ) (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [e, conj_ofReal]
  rw [h1]
  congr 1
  rw [← integral_neg_eq_self (fun x : ℝ => ℓ x * cexp (-(I * x * s))) volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [map_mul, hr, ← Complex.exp_conj]
  have e1 : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; rfl
  have e2 : (starRingEnd ℂ) (-(I * (x : ℂ) * (s : ℂ))) = -(I * -(x : ℂ) * s) := by
    simp only [map_neg, map_mul, conj_I, conj_ofReal]; ring
  rw [e1, he, e2]

theorem lap_zero_im_of_conj {f : ℝ → ℂ} (hf : ∀ s, (starRingEnd ℂ) (f s) = f s) :
    (lap f 0).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold lap
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [map_mul, hf]; simp

theorem integrable_mul_cexp {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f) (s : ℝ) :
    Integrable fun x : ℝ => f x * cexp (-(I * x * s)) := by
  refine hf.norm.mono' (hc.mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have : ‖cexp (-(I * x * s))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, mul_one]

theorem lamF_eq_invT (G : ℂ → ℂ) (s : ℝ) : lamF G s = invT G 0 s := by
  unfold lamF invT; simp

section strip

variable {σ₀ c : ℝ} (S : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c)
include S

theorem WeakStrip.ell_diff : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    DifferentiableAt ℂ (ellF k b kp ξ₁ ζ₁ β) ξ := by
  intro ξ hξ
  obtain ⟨hH, hmem, -, -⟩ := S.strip ξ hξ
  have hE : DifferentiableAt ℂ (Ered k b kp ξ₁ ζ₁ β) ξ :=
    (S.W.G3_factor.1 ξ).div (S.W.kd.H4_differentiable ξ) hH
  exact hE.clog hmem

theorem WeakStrip.ell_bdd : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    ‖ellF k b kp ξ₁ ζ₁ β ξ‖ ≤ c * kp / (1 + ξ.re ^ 2) := fun ξ h => (S.strip ξ h).2.2.1

theorem WeakStrip.psi_diff : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    DifferentiableAt ℂ (psiF k b kp ξ₁ ζ₁ β) ξ := by
  intro ξ hξ
  have hne : ξ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero (hξ.trans S.hσh)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) := ⟨_, rfl⟩
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => a / (ξ ^ 2 + 1)) ξ :=
    (differentiableAt_const a).div h2 hne
  have e : psiF k b kp ξ₁ ζ₁ β = fun ξ : ℂ => ellF k b kp ξ₁ ζ₁ β ξ + a / (ξ ^ 2 + 1) := by
    funext z; rw [ha]; rfl
  rw [e]
  exact (S.ell_diff ξ hξ).add h1

theorem WeakStrip.m_diff : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    DifferentiableAt ℂ (mF k b kp ξ₁ ζ₁ β) ξ := by
  intro ξ hξ
  have e : mF k b kp ξ₁ ζ₁ β = fun ξ : ℂ => ξ * psiF k b kp ξ₁ ζ₁ β ξ := rfl
  have h0 : DifferentiableAt ℂ (fun ξ : ℂ => ξ) ξ := differentiableAt_id
  rw [e]
  exact h0.mul (S.psi_diff ξ hξ)

theorem WeakStrip.m_bdd : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    ‖mF k b kp ξ₁ ζ₁ β ξ‖ ≤ c * kp / (1 + ξ.re ^ 2) := fun ξ h => (S.strip ξ h).2.2.2

/-- The plus part is of order `k_p` on a half plane. -/
theorem WeakStrip.lap_bound {ξ : ℂ} (hξ : -(σ₀ / 2) ≤ ξ.im) :
    ‖lap (lamF (ellF k b kp ξ₁ ζ₁ β)) ξ‖ ≤ c * kp / σ₀ := by
  obtain ⟨Lp, Lm, -, -, h3, -, h5, -⟩ := additive_split S.hσ S.ell_diff S.ell_bdd
  rw [← h5]; exact h3 ξ hξ

/-- The plus part is real at the origin. -/
theorem WeakStrip.lap_zero_im : (lap (lamF (ellF k b kp ξ₁ ζ₁ β)) 0).im = 0 :=
  lap_zero_im_of_conj (lamF_conj S.W.ell_conj S.W.ell_neg)

set_option maxHeartbeats 1600000 in
/-- **Decay of the plus part on the real axis**: `x ℓ₊(x)` is of order `k_p`. -/
theorem WeakStrip.mul_lap_bound (x : ℝ) :
    ‖(x : ℂ) * lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖
      ≤ (c / 2 + c / (2 * σ₀) + (1 / b + A)) * kp := by
  have hσ := S.hσ
  have hkp := S.W.kd.hkp
  have hc := S.hc
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  have haA : |a| ≤ (1 / b + A) * kp := by rw [ha]; exact S.W.aCoef_abs
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → ℂ, ℓ = ellF k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℂ → ℂ, ψ = psiF k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℂ → ℂ, mm = mF k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  have hd := S.ell_diff
  have hb := S.ell_bdd
  have hdψ := S.psi_diff
  have hdm := S.m_diff
  have hbm := S.m_bdd
  rw [← hℓ] at hd hb ⊢
  rw [← hψdef] at hdψ
  rw [← hmm] at hdm hbm
  have hlc := lamF_continuous hσ.le hd hb
  have hmc := lamF_continuous hσ.le hdm hbm
  have ebℓ : ExpBdd (lamF ℓ) (c * kp / 2) (-σ₀) := fun s _ =>
    lamF_bound hd hb s (y := -σ₀) (by rw [abs_neg, abs_of_pos hσ])
  have ebm : ExpBdd (lamF mm) (c * kp / 2) (-σ₀) := fun s _ =>
    lamF_bound hdm hbm s (y := -σ₀) (by rw [abs_neg, abs_of_pos hσ])
  have hiℓ : Integrable fun x : ℝ => ℓ x := real_line_integrable hσ.le hd hb
  have hcℓ : Continuous fun x : ℝ => ℓ x := real_line_continuous hσ.le hd
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun ξ => 1 / (ξ ^ 2 + 1) := ⟨_, rfl⟩
  have hφne : ∀ x : ℝ, ((x : ℂ) ^ 2 + 1) ≠ 0 := fun x => by
    have : (0 : ℝ) < x ^ 2 + 1 := by positivity
    exact_mod_cast this.ne'
  have hcφ : Continuous fun x : ℝ => φ x := by
    rw [hφ]
    exact Continuous.div continuous_const (by fun_prop) hφne
  have hnφ : ∀ x : ℝ, ‖φ x‖ = 1 / (1 + x ^ 2) := by
    intro x
    rw [hφ]
    beta_reduce
    have e : ((x : ℂ) ^ 2 + 1) = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hiφ : Integrable fun x : ℝ => φ x :=
    (integrable_bound_inv 1).mono' hcφ.aestronglyMeasurable
      (Eventually.of_forall fun x => (hnφ x).le)
  have hψ : ∀ ξ, ψ ξ = ℓ ξ + a * φ ξ := by
    intro ξ; rw [hψdef, hℓ, hφ, ha]; unfold psiF; ring
  have hsplit : ∀ s, lamF ψ s = lamF ℓ s + a * (u0 |s| : ℂ) := by
    intro s
    rw [← lamF_lorentz s, ← hφ]
    unfold lamF
    have h1 := integrable_mul_cexp hiℓ hcℓ s
    have h2 := (integrable_mul_cexp hiφ hcφ s).const_mul (a : ℂ)
    rw [show (a : ℂ) * (1 / (2 * Real.pi) * ∫ x : ℝ, φ x * cexp (-(I * x * s)))
      = 1 / (2 * Real.pi) * ∫ x : ℝ, (a : ℂ) * (φ x * cexp (-(I * x * s))) by
        rw [integral_const_mul]; ring, ← mul_add, ← integral_add h1 h2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [hψ]; ring
  -- the derivative of `lamF ψ`
  have e0 : ∀ x : ℝ, ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = x := fun x => by simp
  have hLψ : LineBdd ψ 0 (c * kp + |a|) :=
    ⟨by simp only [e0]; exact real_line_continuous hσ.le hdψ, fun x => by
      rw [e0, hψ]
      refine (norm_add_le _ _).trans ?_
      rw [add_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnφ]
      have h1 := hb (x : ℂ) (by simpa using hσ.le)
      simp only [ofReal_re] at h1
      have e : |a| * (1 / (1 + x ^ 2)) = |a| / (1 + x ^ 2) := by ring
      rw [e]; linarith⟩
  have hmx : ∀ z : ℂ, -(I * z) * ψ z = -I * mm z := by
    intro z; rw [hmm, hψdef]; unfold mF; ring
  have hLm : LineBdd (fun ξ => -(I * ξ) * ψ ξ) 0 (c * kp) :=
    ⟨by
      simp only [e0]
      exact ((continuous_const.mul continuous_ofReal).neg).mul (real_line_continuous hσ.le hdψ),
     fun x => by
      rw [e0, hmx, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have h1 := hbm (x : ℂ) (by simpa using hσ.le)
      simpa using h1⟩
  have hder : ∀ s : ℝ, HasDerivAt (lamF ψ) (-I * lamF mm s) s := by
    intro s
    have h := invT_hasDerivAt hLψ hLm s
    have e1 : invT ψ 0 = lamF ψ := funext fun s => (lamF_eq_invT ψ s).symm
    have e2 : invT (fun ξ => -(I * ξ) * ψ ξ) 0 s = -I * lamF mm s := by
      rw [lamF_eq_invT, ← invT_const_mul]
      exact invT_congr (fun x => hmx _) s
    rw [e1, e2] at h; exact h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = c * kp / 2 + |a| / 2 := ⟨_, rfl⟩
  have ebψ : ExpBdd (lamF ψ) C (-σ₀) := by
    intro s hs
    rw [hsplit, hC, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ebℓ s hs) ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs]
    unfold u0
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp (-s) / 2)]
    have h1 : Real.exp (-s) ≤ Real.exp (-σ₀ * s) :=
      Real.exp_le_exp.mpr (by nlinarith [S.hσh])
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    linarith
  have ebm' : ExpBdd (fun s => -I * lamF mm s) C (-σ₀) := by
    intro s hs
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (ebm s hs).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith [abs_nonneg a]) (Real.exp_nonneg _)
  have hx : -σ₀ < ((x : ℝ) : ℂ).im := by simpa using hσ
  have hd1 := lap_deriv hder (continuous_const.mul hmc) ebψ ebm' hx
  have hl1 : lap (fun s => -I * lamF mm s) x = -I * lap (lamF mm) x := by
    unfold lap
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce; ring
  have hl2 : lap (lamF ψ) x = lap (lamF ℓ) x + a * (1 / 2 * (I / ((x : ℂ) + I))) := by
    rw [← lap_u0 (ξ := (x : ℂ)) (by simp)]
    unfold lap
    have i1 := lap_integrableOn hlc ebℓ hx
    have i2 := (lap_integrableOn (f := fun s => (u0 s : ℂ)) (C := 1 / 2) (a := -1)
      (continuous_ofReal.comp u0_continuous)
      (fun s hs => by rw [Complex.norm_real, Real.norm_eq_abs]; exact u0_bdd s hs)
      (by simp : (-1 : ℝ) < ((x : ℝ) : ℂ).im)).const_mul (a : ℂ)
    beta_reduce at i2 ⊢
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [hsplit, abs_of_pos hs]; ring
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = lap (lamF ℓ) x := ⟨_, rfl⟩
  obtain ⟨Lm, hLm'⟩ : ∃ Lm : ℂ, Lm = lap (lamF mm) x := ⟨_, rfl⟩
  obtain ⟨φp, hφp⟩ : ∃ φp : ℂ, φp = 1 / 2 * (I / ((x : ℂ) + I)) := ⟨_, rfl⟩
  rw [hl1, hl2, ← hL, ← hLm', ← hφp] at hd1
  have key : (x : ℂ) * L = I * lamF ψ 0 + Lm - a * ((x : ℂ) * φp) := by
    linear_combination (-I) * hd1 + ((x : ℂ) * (L + a * φp) - Lm) * I_mul_I
  rw [← hL, key]
  have n1 : ‖lamF ψ 0‖ ≤ C := by
    have := ebψ 0 le_rfl
    simpa using this
  have n2 : ‖Lm‖ ≤ c * kp / 2 / σ₀ := by
    rw [hLm']
    have := lap_norm_le ebm hx
    simpa using this
  have n3 : ‖(x : ℂ) * φp‖ ≤ 1 / 2 := by
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [hφp, norm_mul, norm_mul, h4, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := abs_re_le_norm_add_I (x : ℂ)
    simp only [ofReal_re] at h1
    have h2 : 0 < ‖(x : ℂ) + I‖ := by
      have := half_le_norm_add_I (ξ := (x : ℂ)) (by simp)
      linarith
    have h3 : |x| * (1 / ‖(x : ℂ) + I‖) ≤ 1 := by rw [mul_one_div, div_le_one h2]; exact h1
    nlinarith
  calc ‖I * lamF ψ 0 + Lm - a * ((x : ℂ) * φp)‖
      ≤ ‖I * lamF ψ 0‖ + ‖Lm‖ + ‖(a : ℂ) * ((x : ℂ) * φp)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C + c * kp / 2 / σ₀ + |a| * (1 / 2) := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul (a : ℂ), Complex.norm_real,
          Real.norm_eq_abs]
        exact add_le_add (add_le_add n1 n2) (mul_le_mul_of_nonneg_left n3 (abs_nonneg _))
    _ ≤ (c / 2 + c / (2 * σ₀) + (1 / b + A)) * kp := by
        rw [hC]
        have : c * kp / 2 / σ₀ = c / (2 * σ₀) * kp := by field_simp
        rw [this]; linarith [abs_nonneg a]

end strip

end LatticeFracture
