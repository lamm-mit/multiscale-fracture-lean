/-
# Integrals of even functions from majorants on four zones

Generic piece lemmas for a continuous nonnegative function `F` dominated by a finite sum of
powers on `(a, b]`, by a finite sum of inverse powers on `(a, b]`, or by a finite sum of
inverse powers on `(T, ∞)`, and the assembly for an even function with majorants on
`[0, T₁]`, `[T₁, T₂]` (powers), `[T₂, T₃]` and `[T₃, ∞)` (inverse powers).
-/
import LatticeFracture.WienerHopf.SoftInt

namespace LatticeFracture

open MeasureTheory Set

section pieces

variable {ι : Type*} [Fintype ι]

/-- Powers on `(a, b]`. -/
theorem piece_pow {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) (A : ι → ℝ)
    (n : ι → ℕ) (hle : ∀ t, a ≤ t → t ≤ b → F t ≤ ∑ x, A x * t ^ n x) :
    ∫ t in Ioc a b, F t ≤ ∑ x, A x * ((b ^ (n x + 1) - a ^ (n x + 1)) / ((n x : ℝ) + 1)) := by
  have hc : IntegrableOn F (Ioc a b) :=
    (hF.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have hterm : ∀ x : ι, IntegrableOn (fun t : ℝ => A x * t ^ n x) (Ioc a b) := fun x =>
    ((by fun_prop : Continuous fun t : ℝ => A x * t ^ n x).integrableOn_Icc
      (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have hpi : IntegrableOn (fun t : ℝ => ∑ x, A x * t ^ n x) (Ioc a b) :=
    integrable_finsetSum _ fun x _ => hterm x
  have h1 : ∫ t in Ioc a b, F t ≤ ∫ t in Ioc a b, ∑ x, A x * t ^ n x :=
    setIntegral_mono_on hc hpi measurableSet_Ioc fun t ht => hle t ht.1.le ht.2
  refine h1.trans (le_of_eq ?_)
  rw [integral_finsetSum _ (fun x _ => hterm x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_pow]

/-- `∫_{(a,b]} t^{-(n+2)} = (a^{-(n+1)} - b^{-(n+1)})/(n+1)`. -/
theorem integral_Ioc_inv_pow (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ => 1 / t ^ (n + 2)) (Ioc a b) ∧
      ∫ t in Ioc a b, 1 / t ^ (n + 2)
        = (1 / a ^ (n + 1) - 1 / b ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨ia, ea⟩ := integral_Ioi_inv_pow n ha
  obtain ⟨ib, eb⟩ := integral_Ioi_inv_pow n hb
  have hU : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have ic : IntegrableOn (fun t : ℝ => 1 / t ^ (n + 2)) (Ioc a b) :=
    ia.mono_set Ioc_subset_Ioi_self
  refine ⟨ic, ?_⟩
  have h := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi ic ib
  rw [hU, ea, eb] at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  field_simp at h
  linarith

/-- Inverse powers on `(a, b]`. -/
theorem piece_inv {F : ℝ → ℝ} (hF : Continuous F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (A : ι → ℝ) (n : ι → ℕ) (hle : ∀ t, a ≤ t → t ≤ b → F t ≤ ∑ x, A x / t ^ (n x + 2)) :
    ∫ t in Ioc a b, F t
      ≤ ∑ x, A x * ((1 / a ^ (n x + 1) - 1 / b ^ (n x + 1)) / ((n x : ℝ) + 1)) := by
  have hc : IntegrableOn F (Ioc a b) :=
    (hF.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have hterm : ∀ x : ι, IntegrableOn (fun t : ℝ => A x / t ^ (n x + 2)) (Ioc a b) := by
    intro x
    have := ((integral_Ioc_inv_pow (n x) ha hab).1).const_mul (A x)
    exact IntegrableOn.congr_fun this (fun t _ => by ring) measurableSet_Ioc
  have hpi : IntegrableOn (fun t : ℝ => ∑ x, A x / t ^ (n x + 2)) (Ioc a b) :=
    integrable_finsetSum _ fun x _ => hterm x
  have h1 : ∫ t in Ioc a b, F t ≤ ∫ t in Ioc a b, ∑ x, A x / t ^ (n x + 2) :=
    setIntegral_mono_on hc hpi measurableSet_Ioc fun t ht => hle t ht.1.le ht.2
  refine h1.trans (le_of_eq ?_)
  rw [integral_finsetSum _ (fun x _ => hterm x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (fun t : ℝ => A x / t ^ (n x + 2)) = fun t => A x * (1 / t ^ (n x + 2)) := by
    funext t; ring
  rw [e, integral_const_mul, (integral_Ioc_inv_pow (n x) ha hab).2]

/-- Inverse powers on `(T, ∞)`. -/
theorem piece_far {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) {T : ℝ} (hT : 0 < T)
    (A : ι → ℝ) (n : ι → ℕ) (hle : ∀ t, T ≤ t → F t ≤ ∑ x, A x / t ^ (n x + 2)) :
    IntegrableOn F (Ioi T) ∧
      ∫ t in Ioi T, F t ≤ ∑ x, A x * (1 / (((n x : ℝ) + 1) * T ^ (n x + 1))) := by
  have hterm : ∀ x : ι, IntegrableOn (fun t : ℝ => A x / t ^ (n x + 2)) (Ioi T) := by
    intro x
    have := ((integral_Ioi_inv_pow (n x) hT).1).const_mul (A x)
    exact IntegrableOn.congr_fun this (fun t _ => by ring) measurableSet_Ioi
  have hg : IntegrableOn (fun t : ℝ => ∑ x, A x / t ^ (n x + 2)) (Ioi T) :=
    integrable_finsetSum _ fun x _ => hterm x
  obtain ⟨hi, hv⟩ := integral_Ioi_le_of_le hF h0 hg hle
  refine ⟨hi, hv.trans (le_of_eq ?_)⟩
  rw [integral_finsetSum _ (fun x _ => hterm x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (fun t : ℝ => A x / t ^ (n x + 2)) = fun t => A x * (1 / t ^ (n x + 2)) := by
    funext t; ring
  rw [e, integral_const_mul, (integral_Ioi_inv_pow (n x) hT).2]

end pieces

/-- **Four zones.** -/
theorem int_even_four {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {F : ℝ → ℝ} (hF : Continuous F) (he : ∀ t, F (-t) = F t) (h0 : ∀ t, 0 ≤ F t)
    {T₁ T₂ T₃ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) (h23 : T₂ ≤ T₃)
    (A₁ : ι₁ → ℝ) (n₁ : ι₁ → ℕ) (A₂ : ι₂ → ℝ) (n₂ : ι₂ → ℕ)
    (A₃ : ι₃ → ℝ) (n₃ : ι₃ → ℕ) (A₄ : ι₄ → ℝ) (n₄ : ι₄ → ℕ)
    (hz1 : ∀ t, 0 ≤ t → t ≤ T₁ → F t ≤ ∑ x, A₁ x * t ^ n₁ x)
    (hz2 : ∀ t, T₁ ≤ t → t ≤ T₂ → F t ≤ ∑ x, A₂ x * t ^ n₂ x)
    (hz3 : ∀ t, T₂ ≤ t → t ≤ T₃ → F t ≤ ∑ x, A₃ x / t ^ (n₃ x + 2))
    (hz4 : ∀ t, T₃ ≤ t → F t ≤ ∑ x, A₄ x / t ^ (n₄ x + 2)) :
    Integrable F ∧ ∫ t, F t ≤ 2 * (
      (∑ x, A₁ x * ((T₁ ^ (n₁ x + 1) - 0 ^ (n₁ x + 1)) / ((n₁ x : ℝ) + 1)))
      + (∑ x, A₂ x * ((T₂ ^ (n₂ x + 1) - T₁ ^ (n₂ x + 1)) / ((n₂ x : ℝ) + 1)))
      + (∑ x, A₃ x * ((1 / T₂ ^ (n₃ x + 1) - 1 / T₃ ^ (n₃ x + 1)) / ((n₃ x : ℝ) + 1)))
      + (∑ x, A₄ x * (1 / (((n₄ x : ℝ) + 1) * T₃ ^ (n₄ x + 1))))) := by
  have h2 : 0 < T₂ := h1.trans_le h12
  have h3 : 0 < T₃ := h2.trans_le h23
  have p1 := piece_pow hF h1.le A₁ n₁ hz1
  have p2 := piece_pow hF h12 A₂ n₂ hz2
  have p3 := piece_inv hF h2 h23 A₃ n₃ hz3
  obtain ⟨i4, p4⟩ := piece_far hF h0 h3 A₄ n₄ hz4
  have ic : ∀ a b : ℝ, IntegrableOn F (Ioc a b) := fun a b =>
    (hF.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have i34 : IntegrableOn F (Ioi T₂) := by
    rw [← Ioc_union_Ioi_eq_Ioi h23]; exact (ic T₂ T₃).union i4
  have i24 : IntegrableOn F (Ioi T₁) := by
    rw [← Ioc_union_Ioi_eq_Ioi h12]; exact (ic T₁ T₂).union i34
  have i14 : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi h1.le]; exact (ic 0 T₁).union i24
  have e34 : ∫ t in Ioi T₂, F t = (∫ t in Ioc T₂ T₃, F t) + ∫ t in Ioi T₃, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi h23,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (ic T₂ T₃) i4]
  have e24 : ∫ t in Ioi T₁, F t = (∫ t in Ioc T₁ T₂, F t) + ∫ t in Ioi T₂, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi h12,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (ic T₁ T₂) i34]
  have e14 : ∫ t in Ioi (0 : ℝ), F t = (∫ t in Ioc 0 T₁, F t) + ∫ t in Ioi T₁, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi h1.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (ic 0 T₁) i24]
  obtain ⟨hint, hval⟩ := integrable_of_even he i14
  refine ⟨hint, ?_⟩
  rw [hval, e14, e24, e34]
  linarith

/-- Square of a sum of powers. -/
theorem sq_le_pow_sum {m : ℕ} {h t : ℝ} (p : Fin m → ℝ) (e : Fin m → ℕ)
    (hle : |h| ≤ ∑ i, p i * t ^ e i) :
    h ^ 2 ≤ ∑ x : Fin m × Fin m, p x.1 * p x.2 * t ^ (e x.1 + e x.2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Square of a sum of inverse powers. -/
theorem sq_le_inv_sum {m : ℕ} {h t : ℝ} (ht : 0 < t) (c : Fin m → ℝ) (e : Fin m → ℕ)
    (hle : |h| ≤ ∑ i, c i / t ^ (e i + 1)) :
    h ^ 2 ≤ ∑ x : Fin m × Fin m, c x.1 * c x.2 / t ^ ((e x.1 + e x.2) + 2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

end LatticeFracture
