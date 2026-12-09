/-
# Finite sums of lattice waves and their transforms

* `trig A ξs φ s = ∑ j, A j cos(ξs j · s - φ j)` and its transform:
  `∏ j (ξ² - ξ_j²) · lap trig = trigPoly` (`trig_lap`).
* `ZBdd`: growth `‖f ξ‖ ≤ K (1 + ‖ξ‖)^p` in the closed upper half-plane, integer `p`.
-/
import LatticeFracture.WienerHopf.Wake
import LatticeFracture.WienerHopf.Liouville

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### Growth with integer exponent -/

/-- Growth of order `p ∈ ℤ` in the closed upper half-plane. -/
def ZBdd (f : ℂ → ℂ) (p : ℤ) : Prop :=
  ∃ K : ℝ, ∀ ξ : ℂ, 0 ≤ ξ.im → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ p

theorem one_add_norm_pos (ξ : ℂ) : (0 : ℝ) < 1 + ‖ξ‖ := by
  linarith [norm_nonneg ξ]

theorem ZBdd.mono {f : ℂ → ℂ} {p q : ℤ} (h : ZBdd f p) (hpq : p ≤ q) : ZBdd f q := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K|, fun ξ hξ => ?_⟩
  have h1 : (1 + ‖ξ‖) ^ p ≤ (1 + ‖ξ‖) ^ q := zpow_le_zpow_right₀ (one_le_one_add_norm ξ) hpq
  have h0 : 0 ≤ (1 + ‖ξ‖) ^ p := (zpow_pos (one_add_norm_pos ξ) p).le
  calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ p := hK ξ hξ
    _ ≤ |K| * (1 + ‖ξ‖) ^ p := mul_le_mul_of_nonneg_right (le_abs_self K) h0
    _ ≤ |K| * (1 + ‖ξ‖) ^ q := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)

theorem ZBdd.add {f g : ℂ → ℂ} {p : ℤ} (hf : ZBdd f p) (hg : ZBdd g p) :
    ZBdd (fun ξ => f ξ + g ξ) p := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun ξ hξ => ?_⟩
  calc ‖f ξ + g ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := norm_add_le _ _
    _ ≤ K * (1 + ‖ξ‖) ^ p + L * (1 + ‖ξ‖) ^ p := add_le_add (hK ξ hξ) (hL ξ hξ)
    _ = (K + L) * (1 + ‖ξ‖) ^ p := by ring

theorem ZBdd.mul {f g : ℂ → ℂ} {p q : ℤ} (hf : ZBdd f p) (hg : ZBdd g q) :
    ZBdd (fun ξ => f ξ * g ξ) (p + q) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K * L, fun ξ hξ => ?_⟩
  have h1 := hK ξ hξ
  have h2 := hL ξ hξ
  calc ‖f ξ * g ξ‖ = ‖f ξ‖ * ‖g ξ‖ := norm_mul _ _
    _ ≤ (K * (1 + ‖ξ‖) ^ p) * (L * (1 + ‖ξ‖) ^ q) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = K * L * (1 + ‖ξ‖) ^ (p + q) := by
        rw [zpow_add₀ (one_add_norm_pos ξ).ne']; ring

theorem ZBdd.congr {f g : ℂ → ℂ} {p : ℤ} (h : ZBdd f p) (e : ∀ ξ, g ξ = f ξ) : ZBdd g p := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun ξ hξ => by rw [e]; exact hK ξ hξ⟩

theorem differentiable_finprod {α : Type*} (s : Finset α) {f : α → ℂ → ℂ}
    (h : ∀ j ∈ s, Differentiable ℂ (f j)) : Differentiable ℂ (fun ξ => ∏ j ∈ s, f j ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem zBdd_const (c : ℂ) : ZBdd (fun _ => c) 0 :=
  ⟨‖c‖, fun ξ _ => by simp⟩

theorem zBdd_id : ZBdd (fun ξ => ξ) 1 :=
  ⟨1, fun ξ _ => by rw [zpow_one]; linarith [norm_nonneg ξ]⟩

theorem ZBdd.const_mul {f : ℂ → ℂ} {p : ℤ} (c : ℂ) (hf : ZBdd f p) :
    ZBdd (fun ξ => c * f ξ) p := by
  have := (zBdd_const c).mul hf
  rwa [zero_add] at this

theorem zBdd_sq_sub (c : ℂ) : ZBdd (fun ξ => ξ ^ 2 - c) 2 := by
  have h1 : ZBdd (fun ξ : ℂ => ξ * ξ) 2 := zBdd_id.mul zBdd_id
  have h2 : ZBdd (fun _ : ℂ => -c) 2 := (zBdd_const (-c)).mono (by norm_num)
  exact (h1.add h2).congr fun ξ => by ring

theorem ZBdd.sum {α : Type*} (s : Finset α) {f : α → ℂ → ℂ} {p : ℤ}
    (h : ∀ j ∈ s, ZBdd (f j) p) : ZBdd (fun ξ => ∑ j ∈ s, f j ξ) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun ξ _ => by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun ξ => Finset.sum_insert ha

theorem ZBdd.prod {α : Type*} (s : Finset α) {f : α → ℂ → ℂ} {p : ℤ}
    (h : ∀ j ∈ s, ZBdd (f j) p) : ZBdd (fun ξ => ∏ j ∈ s, f j ξ) (p * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun ξ _ => by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem ha]
    have e : p * ((s.card + 1 : ℕ) : ℤ) = p + p * s.card := by push_cast; ring
    rw [e]
    exact (h1.mul h2).congr fun ξ => Finset.prod_insert ha

/-! ### Trigonometric sums -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite sum of waves. -/
noncomputable def trig (A ξs φ : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ j, A j * Real.cos (ξs j * s - φ j)

/-- Its derivative. -/
noncomputable def trig1 (A ξs φ : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ j, -(A j * ξs j * Real.sin (ξs j * s - φ j))

variable {A ξs φ : ι → ℝ}

theorem trig_hasDerivAt (s : ℝ) : HasDerivAt (trig A ξs φ) (trig1 A ξs φ s) s := by
  unfold trig1
  have : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun s : ℝ => A j * Real.cos (ξs j * s - φ j))
      (-(A j * ξs j * Real.sin (ξs j * s - φ j))) s := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ => ξs j * x - φ j) (ξs j) s := by
      have := ((hasDerivAt_id s).const_mul (ξs j)).sub_const (φ j)
      exact this.congr_deriv (by ring)
    exact (h1.cos.const_mul (A j)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum this

theorem trig_continuous : Continuous (trig A ξs φ) :=
  continuous_finsetSum _ fun j _ => by fun_prop

theorem trig1_continuous : Continuous (trig1 A ξs φ) :=
  continuous_finsetSum _ fun j _ => by fun_prop

theorem abs_trig_le (s : ℝ) : |trig A ξs φ s| ≤ ∑ j, |A j| := by
  unfold trig
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem abs_trig1_le (s : ℝ) : |trig1 A ξs φ s| ≤ ∑ j, |A j * ξs j| := by
  unfold trig1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- `∏ j (ξ² - ξ_j²)`. -/
noncomputable def polyP (ξs : ι → ℝ) (ξ : ℂ) : ℂ := ∏ j, (ξ ^ 2 - (ξs j : ℂ) ^ 2)

/-- `∏ j (ξ² - ξ_j²)` times the transform of the sum of waves. -/
noncomputable def trigPoly (A ξs φ : ι → ℝ) (ξ : ℂ) : ℂ :=
  ∑ j, (A j : ℂ) * (I * ξ * Real.cos (φ j) - ξs j * Real.sin (φ j))
    * ∏ i ∈ Finset.univ.erase j, (ξ ^ 2 - (ξs i : ℂ) ^ 2)

theorem polyP_neg (ξs : ι → ℝ) (ξ : ℂ) : polyP ξs (-ξ) = polyP ξs ξ := by
  unfold polyP; simp only [neg_sq]

theorem polyP_differentiable (ξs : ι → ℝ) : Differentiable ℂ (polyP ξs) := by
  unfold polyP
  exact differentiable_finprod _ fun j _ => by fun_prop

theorem trigPoly_differentiable (A ξs φ : ι → ℝ) : Differentiable ℂ (trigPoly A ξs φ) := by
  unfold trigPoly
  refine Differentiable.fun_sum fun j _ => ?_
  exact Differentiable.mul (by fun_prop) (differentiable_finprod _ fun i _ => by fun_prop)

theorem polyP_zero (ξs : ι → ℝ) : polyP ξs 0 = ∏ j, (-(ξs j : ℂ) ^ 2) := by
  unfold polyP
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

theorem polyP_ne_zero {ξs : ι → ℝ} {z : ℝ} (h : ∀ j, z ^ 2 ≠ ξs j ^ 2) :
    polyP ξs (z : ℂ) ≠ 0 := by
  unfold polyP
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have : z ^ 2 - ξs j ^ 2 ≠ 0 := sub_ne_zero.mpr (h j)
  exact_mod_cast this

theorem polyP_zBdd (ξs : ι → ℝ) : ZBdd (polyP ξs) (2 * (Fintype.card ι : ℤ)) := by
  unfold polyP
  exact ZBdd.prod Finset.univ fun j _ => zBdd_sq_sub _

theorem trigPoly_zBdd (A ξs φ : ι → ℝ) :
    ZBdd (trigPoly A ξs φ) (2 * (Fintype.card ι : ℤ) - 1) := by
  unfold trigPoly
  refine ZBdd.sum _ fun j _ => ?_
  have h1 : ZBdd (fun ξ : ℂ => (A j : ℂ) * (I * ξ * Real.cos (φ j) - ξs j * Real.sin (φ j))) 1 := by
    have a1 : ZBdd (fun ξ : ℂ => (I * Real.cos (φ j)) * ξ) 1 := zBdd_id.const_mul _
    have a2 : ZBdd (fun _ : ℂ => -((ξs j : ℂ) * Real.sin (φ j))) 1 :=
      (zBdd_const _).mono (by norm_num)
    exact ((a1.add a2).const_mul (A j : ℂ)).congr fun ξ => by ring
  have h2 : ZBdd (fun ξ : ℂ => ∏ i ∈ Finset.univ.erase j, (ξ ^ 2 - (ξs i : ℂ) ^ 2))
      (2 * ((Finset.univ.erase j).card : ℤ)) :=
    ZBdd.prod _ fun i _ => zBdd_sq_sub _
  refine (h1.mul h2).mono ?_
  have hc := Finset.card_erase_of_mem (Finset.mem_univ j)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Finset.card_univ] at hc
  omega

/-- Transform of a single wave. -/
theorem single_cos_lap (A ξ₁ φ : ℝ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * lap (fun s => ((A * Real.cos (ξ₁ * s - φ) : ℝ) : ℂ)) ξ
      = A * (I * ξ * Real.cos φ - ξ₁ * Real.sin φ) := by
  have h := lap_wake (ε := 0) (c₀ := 0) (A := A) (ξ₁ := ξ₁) (φ := φ) hξ
  have e : (fun s : ℝ => (w0 0 0 A ξ₁ φ s : ℂ))
      = fun s => ((A * Real.cos (ξ₁ * s - φ) : ℝ) : ℂ) := by
    funext s; simp [w0]
  rw [e] at h
  unfold wakePoly at h
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add] at h
  have hne : ξ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    rw [h0] at hξ
    simp at hξ
  apply mul_left_cancel₀ hne
  linear_combination h

/-- Transform of the linear part of the wake. -/
theorem linear_lap (ε c₀ : ℝ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ξ ^ 2 * lap (fun s => ((-ε * s + c₀ : ℝ) : ℂ)) ξ = ε + I * c₀ * ξ := by
  have h := lap_wake (ε := ε) (c₀ := c₀) (A := 0) (ξ₁ := 0) (φ := 0) hξ
  have e : (fun s : ℝ => (w0 ε c₀ 0 0 0 s : ℂ)) = fun s => ((-ε * s + c₀ : ℝ) : ℂ) := by
    funext s; simp [w0]
  rw [e] at h
  unfold wakePoly at h
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add] at h
  have hne : ξ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    rw [h0] at hξ
    simp at hξ
  apply mul_left_cancel₀ hne
  linear_combination h

/-- **Transform of a finite sum of waves.** -/
theorem trig_lap (A ξs φ : ι → ℝ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    polyP ξs ξ * lap (fun s => (trig A ξs φ s : ℂ)) ξ = trigPoly A ξs φ ξ := by
  have hint : ∀ j ∈ (Finset.univ : Finset ι), Integrable
      (fun s : ℝ => ((A j * Real.cos (ξs j * s - φ j) : ℝ) : ℂ) * cexp (I * ξ * s))
      (volume.restrict (Ioi 0)) := by
    intro j _
    have hb : ExpBdd (fun s : ℝ => ((A j * Real.cos (ξs j * s - φ j) : ℝ) : ℂ)) |A j| 0 := by
      intro s _
      rw [Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact lap_integrableOn (Complex.continuous_ofReal.comp (by fun_prop)) hb hξ
  have e : (fun s : ℝ => (trig A ξs φ s : ℂ) * cexp (I * ξ * s))
      = fun s : ℝ => ∑ j, ((A j * Real.cos (ξs j * s - φ j) : ℝ) : ℂ) * cexp (I * ξ * s) := by
    funext s
    unfold trig
    rw [Complex.ofReal_sum, Finset.sum_mul]
  unfold lap trigPoly
  rw [e, integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := single_cos_lap (A j) (ξs j) (φ j) hξ
  unfold lap at h1
  unfold polyP
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  linear_combination (∏ i ∈ Finset.univ.erase j, (ξ ^ 2 - (ξs i : ℂ) ^ 2)) * h1

end

end LatticeFracture
