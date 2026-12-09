/-
# Integrals of explicit envelopes

Elementary tools to bound `∫ f` and `∫ h²` over the real line for even functions, from a
polynomial majorant on `[0, T]` and a majorant `∑ c_j / t^j` on `[T, ∞)`.
-/
import LatticeFracture.WienerHopf.SoftPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LatticeFracture

open MeasureTheory Set

/-- An even function integrable on `(0, ∞)` is integrable, with twice the integral. -/
theorem integrable_of_even {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t)
    (hi : IntegrableOn f (Ioi 0)) : Integrable f ∧ ∫ t, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
  have e : f = fun x => f |x| := by
    funext x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, he]
  have hIic : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, he, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  have hall : Integrable f := by
    have := hIic.union hi
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hall, ?_⟩
  conv_lhs => rw [e]
  exact integral_comp_abs

theorem integral_Ioi_inv_pow (n : ℕ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => 1 / t ^ (n + 2)) (Ioi T) ∧
      ∫ t in Ioi T, 1 / t ^ (n + 2) = 1 / (((n : ℝ) + 1) * T ^ (n + 1)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : (-((n : ℝ) + 2)) < -1 := by linarith
  have e : ∀ t ∈ Ioi T, t ^ (-((n : ℝ) + 2)) = 1 / t ^ (n + 2) := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    rw [Real.rpow_neg ht0.le, show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, one_div]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt ha hT).congr_fun e measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt ha hT]
    have e2 : -((n : ℝ) + 2) + 1 = -(((n + 1 : ℕ)) : ℝ) := by push_cast; ring
    rw [e2, Real.rpow_neg hT.le, Real.rpow_natCast]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < T ^ (n + 1) := by positivity
    push_cast
    field_simp

theorem integral_Ioc_pow (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioc (0 : ℝ) T, t ^ n = T ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le hT.le, integral_pow]
  simp

/-- Domination on a half line. -/
theorem integral_Ioi_le_of_le {f g : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {T : ℝ}
    (hg : IntegrableOn g (Ioi T)) (hle : ∀ t, T ≤ t → f t ≤ g t) :
    IntegrableOn f (Ioi T) ∧ ∫ t in Ioi T, f t ≤ ∫ t in Ioi T, g t := by
  have hfi : IntegrableOn f (Ioi T) := by
    refine Integrable.mono' hg hf.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (h0 t)]
    exact hle t (le_of_lt ht)
  exact ⟨hfi, setIntegral_mono_on hfi hg measurableSet_Ioi fun t ht => hle t (le_of_lt ht)⟩

/-- The tail majorant `∑ c_j / t^(j+2)`. -/
theorem tail_sum_integral {m : ℕ} (c : Fin m → ℝ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => ∑ j, c j / t ^ ((j : ℕ) + 2)) (Ioi T) ∧
      ∫ t in Ioi T, ∑ j, c j / t ^ ((j : ℕ) + 2)
        = ∑ j, c j / ((((j : ℕ) : ℝ) + 1) * T ^ ((j : ℕ) + 1)) := by
  have hterm : ∀ j : Fin m, IntegrableOn (fun t : ℝ => c j / t ^ ((j : ℕ) + 2)) (Ioi T) := by
    intro j
    have := ((integral_Ioi_inv_pow (j : ℕ) hT).1).const_mul (c j)
    exact IntegrableOn.congr_fun this (fun t _ => by ring) measurableSet_Ioi
  refine ⟨integrable_finsetSum _ fun j _ => hterm j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hterm j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun t : ℝ => c j / t ^ ((j : ℕ) + 2)) = fun t => c j * (1 / t ^ ((j : ℕ) + 2)) := by
    funext t; ring
  rw [e, integral_const_mul, (integral_Ioi_inv_pow (j : ℕ) hT).2]; ring

/-- `L¹` bound from a constant near majorant and a tail majorant. -/
theorem int_even_le {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ t, f (-t) = f t)
    (h0 : ∀ t, 0 ≤ f t) {T M : ℝ} (hT : 0 < T) {m : ℕ} (c : Fin m → ℝ)
    (hnear : ∀ t, 0 ≤ t → t ≤ T → f t ≤ M)
    (htail : ∀ t, T ≤ t → f t ≤ ∑ j, c j / t ^ ((j : ℕ) + 2)) :
    Integrable f ∧
      ∫ t, f t ≤ 2 * (T * M + ∑ j, c j / ((((j : ℕ) : ℝ) + 1) * T ^ ((j : ℕ) + 1))) := by
  obtain ⟨hg, hgi⟩ := tail_sum_integral c hT
  obtain ⟨ht, hti⟩ := integral_Ioi_le_of_le hf h0 hg htail
  have hc : IntegrableOn f (Ioc 0 T) :=
    (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have hU : Ioc 0 T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT.le
  have hall : IntegrableOn f (Ioi 0) := by rw [← hU]; exact hc.union ht
  obtain ⟨hint, hval⟩ := integrable_of_even he hall
  refine ⟨hint, ?_⟩
  rw [hval, ← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc ht]
  have h1 : ∫ t in Ioc 0 T, f t ≤ ∫ _t in Ioc 0 T, M :=
    setIntegral_mono_on hc (integrableOn_const (by simp)) measurableSet_Ioc
      fun t ht => hnear t ht.1.le ht.2
  have h2 : ∫ _t in Ioc 0 T, M = T * M := by
    rw [setIntegral_const]
    simp [hT.le]
  linarith

/-- `L²` bound from a polynomial near majorant and a tail majorant. -/
theorem int_sq_even_le {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ t, |h (-t)| = |h t|) {T : ℝ}
    (hT : 0 < T) {n m : ℕ} (p : Fin n → ℝ) (c : Fin m → ℝ)
    (hnear : ∀ t, 0 ≤ t → t ≤ T → |h t| ≤ ∑ i, p i * t ^ (i : ℕ))
    (htail : ∀ t, T ≤ t → |h t| ≤ ∑ j, c j / t ^ ((j : ℕ) + 1)) :
    Integrable (fun t => h t ^ 2) ∧
      ∫ t, h t ^ 2 ≤ 2 * ((∑ i, ∑ j, p i * p j * T ^ ((i : ℕ) + (j : ℕ) + 1)
            / ((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1))
          + ∑ i, ∑ j, c i * c j / (((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1)
            * T ^ ((i : ℕ) + (j : ℕ) + 1))) := by
  have hf : Continuous fun t => h t ^ 2 := hh.pow 2
  have hev : ∀ t, h (-t) ^ 2 = h t ^ 2 := fun t => by rw [← sq_abs, he, sq_abs]
  have h0 : ∀ t, 0 ≤ h t ^ 2 := fun t => sq_nonneg _
  -- tail
  have hterm : ∀ i j : Fin m,
      IntegrableOn (fun t : ℝ => c i * c j / t ^ (((i : ℕ) + (j : ℕ)) + 2)) (Ioi T) := by
    intro i j
    have := ((integral_Ioi_inv_pow ((i : ℕ) + (j : ℕ)) hT).1).const_mul (c i * c j)
    exact IntegrableOn.congr_fun this (fun t _ => by ring) measurableSet_Ioi
  have hg : IntegrableOn
      (fun t : ℝ => ∑ i, ∑ j, c i * c j / t ^ (((i : ℕ) + (j : ℕ)) + 2)) (Ioi T) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  have hgi : ∫ t in Ioi T, ∑ i, ∑ j, c i * c j / t ^ (((i : ℕ) + (j : ℕ)) + 2)
      = ∑ i, ∑ j, c i * c j / (((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1)
            * T ^ ((i : ℕ) + (j : ℕ) + 1)) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hterm i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun t : ℝ => c i * c j / t ^ (((i : ℕ) + (j : ℕ)) + 2))
        = fun t => c i * c j * (1 / t ^ (((i : ℕ) + (j : ℕ)) + 2)) := by funext t; ring
    rw [e, integral_const_mul, (integral_Ioi_inv_pow ((i : ℕ) + (j : ℕ)) hT).2]
    push_cast; ring
  have htl : ∀ t, T ≤ t → h t ^ 2 ≤ ∑ i, ∑ j, c i * c j / t ^ (((i : ℕ) + (j : ℕ)) + 2) := by
    intro t ht
    have ht0 : 0 < t := hT.trans_le ht
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (htail t ht) 2
    rw [sq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  obtain ⟨ht, hti⟩ := integral_Ioi_le_of_le hf h0 hg htl
  -- near
  have hc : IntegrableOn (fun t => h t ^ 2) (Ioc 0 T) :=
    (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have hpc : Continuous fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, p i * p j * t ^ ((i : ℕ) + (j : ℕ)) := by
    fun_prop
  have hpterm : ∀ i j : Fin n,
      IntegrableOn (fun t : ℝ => p i * p j * t ^ ((i : ℕ) + (j : ℕ))) (Ioc 0 T) := fun i j =>
    ((by fun_prop : Continuous fun t : ℝ => p i * p j * t ^ ((i : ℕ) + (j : ℕ))).integrableOn_Icc
      (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have hpi : IntegrableOn
      (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, p i * p j * t ^ ((i : ℕ) + (j : ℕ))) (Ioc 0 T) :=
    (hpc.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have hpv : ∫ t in Ioc 0 T, ∑ i : Fin n, ∑ j : Fin n, p i * p j * t ^ ((i : ℕ) + (j : ℕ))
      = ∑ i, ∑ j, p i * p j * T ^ ((i : ℕ) + (j : ℕ) + 1)
            / ((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hpterm i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hpterm i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_Ioc_pow _ hT]
    ring
  have hnr : ∀ t ∈ Ioc 0 T, h t ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, p i * p j * t ^ ((i : ℕ) + (j : ℕ)) := by
    intro t ht
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hnear t ht.1.le ht.2) 2
    rw [sq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : ∫ t in Ioc 0 T, h t ^ 2
      ≤ ∫ t in Ioc 0 T, ∑ i : Fin n, ∑ j : Fin n, p i * p j * t ^ ((i : ℕ) + (j : ℕ)) :=
    setIntegral_mono_on hc hpi measurableSet_Ioc hnr
  have hU : Ioc 0 T ∪ Ioi T = Ioi 0 := Ioc_union_Ioi_eq_Ioi hT.le
  have hall : IntegrableOn (fun t => h t ^ 2) (Ioi 0) := by rw [← hU]; exact hc.union ht
  obtain ⟨hint, hval⟩ := integrable_of_even hev hall
  refine ⟨hint, ?_⟩
  rw [hval, ← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc ht]
  rw [hpv] at h1
  rw [hgi] at hti
  linarith

end LatticeFracture
