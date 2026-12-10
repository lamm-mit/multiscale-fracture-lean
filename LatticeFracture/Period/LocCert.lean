/-
Soundness of the local sign certificate, part 3: the checks hold at all times of both phases
of the period, for every orbit close to the approximate fixed point and every switch time of
the bracket.
-/
import LatticeFracture.Period.LocEncl

namespace LatticeFracture.Period

open LatticeFracture.Cert

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-- The checked properties of a state. -/
def Pchk (z : E) : Prop :=
  (∀ c ∈ checks, (c.2.1 : ℝ) ≤ evR c.1 z ∧ evR c.1 z ≤ (c.2.2 : ℝ)) ∧ ‖z‖ ≤ 250

theorem phase_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S a b : ℕ) (hS : 0 < S) (hb : 0 < b)
    (D : ℚ) (h : ℝ) (hh : 0 ≤ h) (hΔD : (a : ℝ) / b + h ≤ (D : ℝ))
    (hD : (D : ℝ) * (437 / 100) ≤ 1 / 4) (v : LState) (y : E) (hg : Good S v y) (n : ℕ)
    (hiv : ∀ i < n + 1, livOK ns S D SCert.K (LState.chain ns S a b v i) checks = true)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ (n + 1 : ℕ) * ((a : ℝ) / b) + h) :
    Pchk (NormedSpace.exp (t • genOp (2 ^ 256) ns) y) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hΔ : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  obtain ⟨i, hi, s, hs0, hs1, rfl⟩ := cover ((a : ℝ) / b) h hΔ hh n t ht0 ht
  have hr : (a : ℝ) / b * (437 / 100) ≤ 1 / 4 := by nlinarith
  have hch := chain_sound hns S a b hS hb hr v y hg i
  have e : NormedSpace.exp ((i * ((a : ℝ) / b) + s) • genOp (2 ^ 256) ns) y
      = NormedSpace.exp (s • genOp (2 ^ 256) ns)
        (((NormedSpace.exp (((a : ℝ) / b) • genOp (2 ^ 256) ns)) ^ i) y) := by
    have e1 := exp_add_smul (genOp (2 ^ 256) ns) s (i * ((a : ℝ) / b))
    rw [add_comm s] at e1
    rw [e1, exp_nat_smul]
    rfl
  rw [e]
  have := liv_sound hns S hS D SCert.K _ checks (hiv i (by omega)) hD _ hch s hs0
    (le_trans hs1 hΔD)
  refine ⟨this.1, le_trans this.2 (le_of_eq ?_)⟩
  norm_num [SCert.K]

theorem init_good (c : SCert) (hV : c.V.vecOK PCert.MV = true) (x : E) (hx0 : x 0 = 1)
    (hx : ‖x - op c.V c.S one‖ ≤ (c.eps0 : ℝ)) : Good c.S c.init x := by
  refine ⟨hx0, ?_, ?_⟩
  · have e : x = op c.V c.S one + (x - op c.V c.S one) := by abel
    have := norm_op_one_le hV c.S
    show ‖x‖ ≤ (((c.V.rsMax : ℚ) / c.S + c.eps0 : ℚ) : ℝ)
    push_cast
    rw [e]
    exact le_trans (norm_add_le _ _) (add_le_add this hx)
  · intro k hk
    have b : ∀ p, |x p - (c.V.rsum p : ℝ) / c.S| ≤ (c.eps0 : ℝ) := by
      intro p
      have := E.abs_apply_le_norm (x - op c.V c.S one) p
      rw [E.sub_apply, op_one_apply hV] at this
      exact le_trans this hx
    have g : c.init.L[k] = (c.V.rsum (idxOf (c.lo0 + k) 0), c.V.rsum (idxOf (c.lo0 + k) 1)) := by
      show c.initL[k] = _
      simp [SCert.initL]
    rw [g]
    exact ⟨b _, b _⟩

/-- All checks hold along the whole period. -/
theorem cert_sound (c : SCert) (hok : c.ok = true) (x : E) (hx0 : x 0 = 1)
    (hx : ‖x - op c.V c.S one‖ ≤ (c.eps0 : ℝ)) (τ : ℝ)
    (hτ : |τ - 4 * ((c.a1 : ℝ) / c.b1)| ≤ (c.h : ℝ))
    (hT : (20 : ℝ) / 19 - 4 * ((c.a1 : ℝ) / c.b1) = 16 * ((c.a2 : ℝ) / c.b2)) :
    (∀ t, 0 ≤ t → t ≤ τ → Pchk (NormedSpace.exp (t • genOp (2 ^ 256) (-2)) x))
    ∧ (∀ s, 0 ≤ s → s ≤ 20 / 19 - τ → Pchk (NormedSpace.exp (s • genOp (2 ^ 256) (-1))
        (NormedSpace.exp (τ • genOp (2 ^ 256) (-2)) x))) := by
  unfold SCert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨hV, hS, hb1, hb2, hh⟩, hhα⟩, hd1⟩, hd2⟩, hA⟩, hBc⟩ := hok
  have hhr : (0 : ℝ) ≤ c.h := by exact_mod_cast hh
  have hhα' : (c.h : ℝ) * (437 / 100) ≤ 1 / 2 := by
    have : ((c.h * Lalpha : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hhα
    unfold Lalpha at this; push_cast at this; exact this
  have hd1' : (c.a1 : ℝ) / c.b1 + (c.h : ℝ) ≤ (SCert.D1 : ℝ) := by
    have : (((c.a1 : ℚ) / c.b1 + c.h : ℚ) : ℝ) ≤ (SCert.D1 : ℝ) := by exact_mod_cast hd1
    push_cast at this; exact this
  have hd2' : (c.a2 : ℝ) / c.b2 + (c.h : ℝ) ≤ (SCert.D2 : ℝ) := by
    have : (((c.a2 : ℚ) / c.b2 + c.h : ℚ) : ℝ) ≤ (SCert.D2 : ℝ) := by exact_mod_cast hd2
    push_cast at this; exact this
  have hD1 : (SCert.D1 : ℝ) * (437 / 100) ≤ 1 / 4 := by norm_num [SCert.D1]
  have hD2 : (SCert.D2 : ℝ) * (437 / 100) ≤ 1 / 4 := by norm_num [SCert.D2]
  have hb1r : (0 : ℝ) < c.b1 := by exact_mod_cast hb1
  have hΔ1 : (0 : ℝ) ≤ (c.a1 : ℝ) / c.b1 := by positivity
  have hτ' := abs_le.mp hτ
  have g0 := init_good c hV x hx0 hx
  have nsA : (-2 : ℤ) = -2 ∨ (-2 : ℤ) = -1 ∨ (-2 : ℤ) = 0 := Or.inl rfl
  have nsB : (-1 : ℤ) = -2 ∨ (-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 := Or.inr (Or.inl rfl)
  refine ⟨?_, ?_⟩
  · intro t ht0 ht
    refine phase_sound nsA c.S c.a1 c.b1 hS hb1 SCert.D1 c.h hhr hd1' hD1 c.init x g0 3
      (fun i hi => hA i (by omega)) t ht0 ?_
    push_cast; linarith [hτ'.2]
  · -- the state at the switch
    have hr1 : (c.a1 : ℝ) / c.b1 * (437 / 100) ≤ 1 / 4 := by nlinarith
    have g4 := chain_sound nsA c.S c.a1 c.b1 hS hb1 hr1 c.init x g0 4
    set A := genOp (2 ^ 256) (-2) with hAdef
    have hgen : ‖A‖ ≤ 437 / 100 := norm_genOp_le nsA
    set y4 := ((NormedSpace.exp (((c.a1 : ℝ) / c.b1) • A)) ^ 4) x with hy4
    set δ := τ - 4 * ((c.a1 : ℝ) / c.b1) with hδ
    have ez : NormedSpace.exp (τ • A) x = NormedSpace.exp (δ • A) y4 := by
      have e1 := exp_add_smul A δ (4 * ((c.a1 : ℝ) / c.b1))
      have e2 := exp_nat_smul A ((c.a1 : ℝ) / c.b1) 4
      have e3 : δ + 4 * ((c.a1 : ℝ) / c.b1) = τ := by rw [hδ]; ring
      rw [e3] at e1
      push_cast at e2
      rw [e1, e2]
      rfl
    have hxn : ‖δ • A‖ ≤ (c.h : ℝ) * (437 / 100) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hτ hgen (norm_nonneg _) hhr
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have n1 := norm_exp_le_of hid (δ • A) hxn (by linarith)
    have n2 := norm_exp_sub_one_le (δ • A) hxn (by linarith)
    obtain ⟨g40, g4N, g4A⟩ := g4
    have hN0 : (0 : ℝ) ≤ (c.vA 4).N := le_trans (norm_nonneg _) g4N
    have gS : Good c.S c.vS (NormedSpace.exp (τ • A) x) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hAdef, exp_apply_zero hB nsA]; exact hx0
      · rw [ez]
        show _ ≤ (((1 + 2 * (c.h * Lalpha)) * (c.vA 4).N : ℚ) : ℝ)
        unfold Lalpha
        push_cast
        refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
        exact mul_le_mul n1 g4N (norm_nonneg _) (by positivity)
      · rw [ez]
        have hd : ‖NormedSpace.exp (δ • A) y4 - y4‖
            ≤ 2 * ((c.h : ℝ) * (437 / 100)) * ((c.vA 4).N : ℝ) := by
          have := ContinuousLinearMap.le_opNorm (NormedSpace.exp (δ • A) - 1) y4
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at this
          refine le_trans this ?_
          exact mul_le_mul n2 g4N (norm_nonneg _) (by positivity)
        have ap := g4A.pert hd
        show Appr _ _ (c.vA 4).lo (c.vA 4).L
          (((c.vA 4).e + 2 * (c.h * Lalpha) * (c.vA 4).N : ℚ) : ℝ)
        unfold Lalpha
        push_cast
        exact ap
    intro s hs0 hs
    have hb2r : (0 : ℝ) < c.b2 := by exact_mod_cast hb2
    refine phase_sound nsB c.S c.a2 c.b2 hS hb2 SCert.D2 c.h hhr hd2' hD2 c.vS _ gS 15
      (fun i hi => hBc i (by omega)) s hs0 ?_
    push_cast
    linarith [hτ'.1]

end LatticeFracture.Period
