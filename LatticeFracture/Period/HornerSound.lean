/-
Soundness of the Horner recursion: the table it produces is within the computed error of the
Taylor polynomial of the flow, hence of the flow itself.
-/
import LatticeFracture.Period.Flow
import LatticeFracture.Period.TabSem
import LatticeFracture.Period.ExpTail
import Mathlib.Tactic.Module

namespace LatticeFracture.Period

open LatticeFracture.Cert

theorem op_cst {B v : ℕ} (hv : v < B) (lo : ℤ) {n : ℕ} (hn : 2 ≤ n) (S : ℕ) :
    op (Tab.cst B v lo n) S = ((v : ℝ) / S) • ContinuousLinearMap.id ℝ E := by
  ext x p
  simp only [op, KOp_apply, kact, sem, show (Tab.cst B v lo n).len = 1 from rfl,
    show (Tab.cst B v lo n).off = 0 from rfl, Finset.sum_range_one, Tab.get_cst hv lo hn]
  simp

/-- Scale 1 versus scale `S`. -/
theorem op_one_scale (T : Tab) {S : ℕ} (hS : 0 < S) : op T 1 = (S : ℝ) • op T S := by
  have h := op_scale T 1 S
  rw [one_mul] at h
  rw [h, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hS.ne'), one_smul]

/-- The algebra of one Horner step. -/
theorem horner_alg {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A P h R Dop Xop : 𝔸) (a b g S j : ℝ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hS : S ≠ 0) (hj : j ≠ 0) (hX : Xop = A * h)
    (hD : Dop = a • ((g * S) • Xop) + ((g * b * j) * S) • (1 : 𝔸) - (g * b * j) • (S • R)) :
    (1 + j⁻¹ • (((a / b) • A) * P)) - R
      = j⁻¹ • (((a / b) • A) * (P - h)) + ((g * b * j) * S)⁻¹ • Dop := by
  subst hX hD
  simp only [smul_mul_assoc, mul_sub, smul_sub, smul_add, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- Error propagation in one Horner step. -/
theorem horner_step_bound {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (A P h R Dop Xop : 𝔸)
    (a b g S j α e dn : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hg : 0 < g) (hS : 0 < S) (hj : 0 < j)
    (hX : Xop = A * h)
    (hD : Dop = a • ((g * S) • Xop) + ((g * b * j) * S) • (1 : 𝔸) - (g * b * j) • (S • R))
    (hA : ‖A‖ ≤ α) (he : ‖P - h‖ ≤ e) (hd : ‖Dop‖ ≤ dn) :
    ‖(1 + j⁻¹ • (((a / b) • A) * P)) - R‖ ≤ a / (b * j) * α * e + dn / ((g * b * j) * S) := by
  rw [horner_alg A P h R Dop Xop a b g S j hb.ne' hg.ne' hS.ne' hj.ne' hX hD]
  have hα0 : 0 ≤ α := le_trans (norm_nonneg _) hA
  have he0 : 0 ≤ e := le_trans (norm_nonneg _) he
  have hx : ‖(a / b) • A‖ ≤ a / b * α := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have h1 : ‖j⁻¹ • (((a / b) • A) * (P - h))‖ ≤ j⁻¹ * (a / b * α * e) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (norm_mul_le _ _) (mul_le_mul hx he (norm_nonneg _) (by positivity))
  have h2 : ‖((g * b * j) * S)⁻¹ • Dop‖ ≤ ((g * b * j) * S)⁻¹ * dn := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) (le_of_eq ?_))
  field_simp

/-- **Soundness of the Horner recursion** against the Horner polynomial. -/
theorem horner_sound (G : Tab) (g a b S : ℕ) (offH : ℤ) (lenH : ℕ) (MG tH tD : ℕ) (α : ℚ) (J : ℕ)
    (hg : 0 < g) (hb : 0 < b) (hS : 0 < S) (hα : ‖op G g‖ ≤ (α : ℝ))
    (h0 : op (horner G g a b S offH lenH MG tH tD α J 0).H S = 1)
    (k : ℕ) (hk : k ≤ J) (hok : (horner G g a b S offH lenH MG tH tD α J k).ok = true) :
    ‖hpoly (((a : ℝ) / b) • op G g) J k - op (horner G g a b S offH lenH MG tH tD α J k).H S‖
      ≤ ((horner G g a b S offH lenH MG tH tD α J k).err : ℝ) := by
  induction k with
  | zero =>
    have e0 : hpoly (((a : ℝ) / b) • op G g) J 0
        - op (horner G g a b S offH lenH MG tH tD α J 0).H S = 0 := by
      rw [h0]; exact sub_self (1 : E →L[ℝ] E)
    rw [e0]
    have hz : ‖(0 : E →L[ℝ] E)‖ = 0 := norm_zero
    refine le_of_eq_of_le hz ?_
    show (0 : ℝ) ≤ ((0 : ℚ) : ℝ)
    simp
  | succ k ih =>
    set st := horner G g a b S offH lenH MG tH tD α J k with hst
    set j := J - k with hj
    set lo := st.H.lo - (G.off + G.len - 1) with hlo
    set n := st.H.rows.length + G.len - 1 with hn
    set X := G.mul st.H lo n with hXd
    set c := g * b * j with hc
    set I := Tab.cst G.B 1 lo n with hId
    set Y := Tab.lin a X (c * S) I with hYd
    set H' := Y.rnd c tH offH lenH with hH'd
    set D := Tab.lin 1 Y c H'.neg with hDd
    set W := D.nrmW tD with hWd
    set MH := 2 ^ tH - 1 with hMH
    set MX := up (G.len * (MG * MH)) with hMX
    set MY := up (a * MX + c * S) with hMY
    have hH : (horner G g a b S offH lenH MG tH tD α J (k + 1)).H = H' := rfl
    have herr : (horner G g a b S offH lenH MG tH tD α J (k + 1)).err
        = (a : ℚ) / (b * j) * α * st.err + (W.nrmF : ℚ) / (c * S) := rfl
    have hokeq : (horner G g a b S offH lenH MG tH tD α J (k + 1)).ok
        = (st.ok && G.mulOK st.H lo n MG MH && Tab.linOK a X (c * S) I MX 1
          && Tab.linOK 1 Y c H'.neg MY MH && D.nrmOK W (up (MY + c * MH)) (2 ^ tD - 1)) := rfl
    rw [hokeq] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨hok0, hmul⟩, hlin1⟩, hlin2⟩, hnrm⟩ := hok
    have ih' := ih (by omega) hok0
    have hj1 : 1 ≤ j := by omega
    have hc1 : 1 ≤ c * S := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hn2 : 2 ≤ n := by
      have := hmul
      simp only [Tab.mulOK, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1.1.2
    have hB1 : 1 < G.B := by
      have := hlin1
      simp only [Tab.linOK, Bool.and_eq_true, decide_eq_true_eq] at this
      have h3 : a * MX + c * S * 1 < X.B := this.2
      have h4 : X.B = G.B := rfl
      omega
    have hX := op_mul hmul g S
    have hY := op_lin hlin1 1
    have hI : op I 1 = ContinuousLinearMap.id ℝ E := by
      rw [hId, op_cst hB1 lo hn2 1]; simp
    have hD := op_lin hlin2 1
    rw [op_neg] at hD
    rw [hI, op_one_scale X (S := g * S) (by positivity)] at hY
    rw [hY, op_one_scale H' hS] at hD
    have hDn : ‖op D 1‖ ≤ (W.nrmF : ℝ) := by
      have := norm_op_le D 1
      have h' : (D.nrm : ℝ) ≤ (W.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnrm
      simp only [Nat.cast_one, div_one] at this
      exact le_trans this h'
    have key := horner_step_bound (op G g) (hpoly (((a : ℝ) / b) • op G g) J k) (op st.H S)
      (op H' S) (op D 1) (op X (g * S)) (a : ℝ) b g S j α st.err W.nrmF (by positivity)
      (by exact_mod_cast hb) (by exact_mod_cast hg) (by exact_mod_cast hS)
      (by exact_mod_cast hj1) hX (by
        rw [hD]
        push_cast
        rw [hc]
        push_cast
        have e1 : ContinuousLinearMap.id ℝ E = (1 : E →L[ℝ] E) := rfl
        rw [e1]
        module) hα ih' hDn
    rw [hH, herr]
    refine le_trans key (le_of_eq ?_)
    rw [hc]
    push_cast
    rfl

end LatticeFracture.Period
