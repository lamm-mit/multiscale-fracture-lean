/-
The period map as a table: flows of the two phases (uniformly on a small interval of switch
times), shift, and the chain of squarings.  All side conditions are Boolean and are checked by
the kernel for concrete parameters.
-/
import LatticeFracture.Period.GenSpec

namespace LatticeFracture.Cert

/-- Enlarge the error so that the table also approximates the flow at nearby times:
`d` bounds `|t - t₀| ‖A‖`. -/
def AState.fat (s : AState) (S : ℕ) (d : ℚ) : AState :=
  { T := s.T
    err := s.err + ((s.T.nrmF : ℚ) / S + s.err) * (2 * d)
    ok := s.ok && decide (d ≤ 1) && s.T.nrmOK s.T (2 ^ 68 - 1) (2 ^ 68 - 1) }

/-- Parameters of a certificate. -/
structure Par where
  B : ℕ
  S : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  h : ℚ

def Par.alpha : ℚ := 437 / 100

def Par.flow1 (P : Par) : AState :=
  expState (genTab P.B (-2)) 300 P.a1 P.b1 P.S (-26) 53 1023 68 70 Par.alpha 12

def Par.flow2 (P : Par) : AState :=
  expState (genTab P.B (-1)) 300 P.a2 P.b2 P.S (-26) 53 1023 68 70 Par.alpha 12

def Par.sqr (P : Par) (s : AState) : AState := mulStep P.S 2 P.S P.S 68 68 68 s s

/-- Flow of phase A over the time `4 a1 / b1`, valid for times within `h` of it. -/
def Par.E1 (P : Par) : AState := (P.sqr (P.sqr P.flow1)).fat P.S (P.h * Par.alpha)

/-- Flow of phase B over the time `16 a2 / b2`, valid for times within `h` of it. -/
def Par.E2 (P : Par) : AState :=
  (P.sqr (P.sqr (P.sqr (P.sqr P.flow2)))).fat P.S (P.h * Par.alpha)

def Par.E21 (P : Par) : AState := mulStep P.S 2 P.S P.S 68 68 68 P.E2 P.E1

/-- Table of the period map (shift after the two flows) at scale `S`. -/
def Par.M (P : Par) : AState := mulStep 5 2 5 P.S 3 68 68 ⟨shiftTab P.B, 0, true⟩ P.E21

def Par.okM (P : Par) : Bool :=
  P.M.ok && decide (0 < P.S ∧ 1445 < P.B ∧ 0 ≤ P.h)

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

section abstract

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem norm_exp_sub_one_le (x : 𝔸) {r : ℝ} (hr : ‖x‖ ≤ r) (h1 : r ≤ 1) :
    ‖NormedSpace.exp x - 1‖ ≤ 2 * r := by
  have := norm_exp_sub_partial_le x (N := 1) one_pos hr (by push_cast; linarith)
  simpa using this

/-- A table close to the flow at time `t₀` is close to the flow at nearby times. -/
theorem exp_fat (A R : 𝔸) (t t₀ α d e nR : ℝ) (hA : ‖A‖ ≤ α) (ht : |t - t₀| * α ≤ d)
    (hd : d ≤ 1) (h : ‖NormedSpace.exp (t₀ • A) - R‖ ≤ e) (hR : ‖R‖ ≤ nR) :
    ‖NormedSpace.exp (t • A) - R‖ ≤ e + (nR + e) * (2 * d) := by
  have hc : Commute (t₀ • A) ((t - t₀) • A) :=
    ((Commute.refl A).smul_left t₀).smul_right (t - t₀)
  have e1 : NormedSpace.exp (t • A)
      = NormedSpace.exp (t₀ • A) * NormedSpace.exp ((t - t₀) • A) := by
    have hball : ∀ y : 𝔸, y ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
      intro y
      rw [NormedSpace.expSeries_radius_eq_top ℝ 𝔸]
      simp
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc (hball _) (hball _), ← add_smul]
    congr 2; ring
  have hx : ‖(t - t₀) • A‖ ≤ d := by
    rw [norm_smul, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) ht
  have h2 := norm_exp_sub_one_le _ hx hd
  have h3 : ‖NormedSpace.exp (t₀ • A)‖ ≤ nR + e := by
    have : NormedSpace.exp (t₀ • A) = R + (NormedSpace.exp (t₀ • A) - R) := by abel
    rw [this]; exact le_trans (norm_add_le _ _) (add_le_add hR h)
  have e2 : NormedSpace.exp (t • A) - R
      = (NormedSpace.exp (t₀ • A) - R)
        + NormedSpace.exp (t₀ • A) * (NormedSpace.exp ((t - t₀) • A) - 1) := by
    rw [e1]; noncomm_ring
  rw [e2]
  refine le_trans (norm_add_le _ _) (add_le_add h ?_)
  exact le_trans (norm_mul_le _ _)
    (mul_le_mul h3 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h3))

theorem exp_sq (A : 𝔸) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((2 * t) • A) := by
  have hball : ∀ y : 𝔸, y ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    intro y
    rw [NormedSpace.expSeries_radius_eq_top ℝ 𝔸]
    simp
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _) (hball _) (hball _),
    ← add_smul]
  congr 2; ring

end abstract

theorem mulStep_ok_left (c h' SA SC tA tC tR : ℕ) (a b : AState)
    (h : (mulStep c h' SA SC tA tC tR a b).ok = true) : a.ok = true := by
  have e : (mulStep c h' SA SC tA tC tR a b).ok = (a.ok && b.ok && _ && _ && _ && _ && _) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem mulStep_ok_right (c h' SA SC tA tC tR : ℕ) (a b : AState)
    (h : (mulStep c h' SA SC tA tC tR a b).ok = true) : b.ok = true := by
  have e : (mulStep c h' SA SC tA tC tR a b).ok = (a.ok && b.ok && _ && _ && _ && _ && _) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

/-- Generator of the phase with stiff bonds from `ns` on. -/
noncomputable def genOp (B : ℕ) (ns : ℤ) : E →L[ℝ] E := op (genTab B ns) 300

/-- Shift by one atom in weighted coordinates. -/
noncomputable def shiftOp (B : ℕ) : E →L[ℝ] E := op (shiftTab B) 5

theorem flow_sound0 (G : Tab) (a b S : ℕ)
    (hok : (expState G 300 a b S (-26) 53 1023 68 70 Par.alpha 12).ok = true) :
    ‖NormedSpace.exp (((a : ℝ) / b) • op G 300)
        - op (expState G 300 a b S (-26) 53 1023 68 70 Par.alpha 12).T S‖
      ≤ ((expState G 300 a b S (-26) 53 1023 68 70 Par.alpha 12).err : ℝ)
    ∧ ‖op G 300‖ ≤ (Par.alpha : ℝ) := by
  refine ⟨expState_sound G 300 a b S (-26) 53 1023 68 70 Par.alpha 12 hok, ?_⟩
  have hokeq : (expState G 300 a b S (-26) 53 1023 68 70 Par.alpha 12).ok
      = ((horner G 300 a b S (-26) 53 1023 68 70 Par.alpha 12 12).ok
        && decide ((G.nrm : ℚ) / (300 : ℕ) ≤ Par.alpha)
        && decide (2 * ((a : ℚ) / b * Par.alpha) ≤ (12 : ℕ) + 2)
        && decide ((-26 : ℤ) ≤ 0 ∧ 0 < (-26 : ℤ) + (53 : ℕ) ∧ S < G.B ∧ 2 ≤ G.rows.length)
        && decide (0 < 300 ∧ 0 < b ∧ 0 < S)) := rfl
  rw [hokeq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine le_trans (norm_op_le G 300) ?_
  have : (((G.nrm : ℚ) / (300 : ℕ) : ℚ) : ℝ) ≤ (Par.alpha : ℝ) := by exact_mod_cast hok.1.1.1.2
  simpa using this

theorem fat_ok (s : AState) (S : ℕ) (d : ℚ) (h : (s.fat S d).ok = true) : s.ok = true := by
  have e : (s.fat S d).ok = (s.ok && _ && _) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- A table for the flow at time `t₀` with enlarged error is valid at nearby times. -/
theorem fat_sound (s : AState) (S : ℕ) (d : ℚ) (A : E →L[ℝ] E) (α t t₀ : ℝ)
    (hok : (s.fat S d).ok = true) (hA : ‖A‖ ≤ α) (ht : |t - t₀| * α ≤ d)
    (h : ‖NormedSpace.exp (t₀ • A) - op s.T S‖ ≤ (s.err : ℝ)) :
    ‖NormedSpace.exp (t • A) - op (s.fat S d).T S‖ ≤ ((s.fat S d).err : ℝ) := by
  have hokeq : (s.fat S d).ok
      = (s.ok && decide (d ≤ 1) && s.T.nrmOK s.T (2 ^ 68 - 1) (2 ^ 68 - 1)) := rfl
  rw [hokeq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hd⟩, hnT⟩ := hok
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have key := exp_fat A (op s.T S) t t₀ α d s.err ((s.T.nrmF : ℝ) / S) hA ht hd' h (by
      refine le_trans (norm_op_le _ _) ?_
      have h' : (s.T.nrm : ℝ) ≤ (s.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnT
      exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _))
  have herr : (s.fat S d).err = s.err + ((s.T.nrmF : ℚ) / S + s.err) * (2 * d) := rfl
  have hT : (s.fat S d).T = s.T := rfl
  rw [herr, hT]
  refine le_trans key (le_of_eq ?_)
  push_cast; ring

/-- The linear period map on the extended state: flow of phase A for the time `t1`, flow of
phase B for the time `t2`, shift by one atom. -/
noncomputable def periodOp (B : ℕ) (t1 t2 : ℝ) : E →L[ℝ] E :=
  shiftOp B * (NormedSpace.exp (t2 • genOp B (-1)) * NormedSpace.exp (t1 • genOp B (-2)))

/-- **The period-map table is within the computed error of the period map**, for all phase
durations within `h` of the nominal ones.  Also the table of the phase-A flow. -/
theorem M_sound (P : Par) (hok : P.okM = true) (t1 t2 : ℝ)
    (h1 : |t1 - 4 * ((P.a1 : ℝ) / P.b1)| ≤ P.h) (h2 : |t2 - 16 * ((P.a2 : ℝ) / P.b2)| ≤ P.h) :
    ‖periodOp P.B t1 t2 - op P.M.T P.S‖ ≤ (P.M.err : ℝ)
    ∧ ‖NormedSpace.exp (t1 • genOp P.B (-2)) - op P.E1.T P.S‖ ≤ (P.E1.err : ℝ) := by
  unfold Par.okM at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hM, hS, hB, hh⟩ := hok
  have hα : (0 : ℝ) ≤ (Par.alpha : ℝ) := by unfold Par.alpha; norm_num
  have hE21 : P.E21.ok = true := mulStep_ok_right _ _ _ _ _ _ _ _ _ hM
  have hE2 : P.E2.ok = true := mulStep_ok_left _ _ _ _ _ _ _ _ _ hE21
  have hE1 : P.E1.ok = true := mulStep_ok_right _ _ _ _ _ _ _ _ _ hE21
  have hE1' := fat_ok _ _ _ hE1
  have hE2' := fat_ok _ _ _ hE2
  have sqok : ∀ s : AState, (P.sqr s).ok = true → s.ok = true :=
    fun s h => mulStep_ok_left _ _ _ _ _ _ _ _ _ h
  have sqs : ∀ (s : AState) (t : ℝ) (A : E →L[ℝ] E), (P.sqr s).ok = true →
      ‖NormedSpace.exp (t • A) - op s.T P.S‖ ≤ (s.err : ℝ) →
      ‖NormedSpace.exp ((2 * t) • A) - op (P.sqr s).T P.S‖ ≤ ((P.sqr s).err : ℝ) := by
    intro s t A h hX
    have e := exp_sq A t
    rw [← e]
    exact mulStep_sound P.S 2 P.S P.S 68 68 68 P.S s s _ _ hS hS hS rfl hX hX h
  obtain ⟨f1, n1⟩ := flow_sound0 (genTab P.B (-2)) P.a1 P.b1 P.S (sqok _ (sqok _ hE1'))
  obtain ⟨f2, n2⟩ := flow_sound0 (genTab P.B (-1)) P.a2 P.b2 P.S
    (sqok _ (sqok _ (sqok _ (sqok _ hE2'))))
  have g1 := sqs _ _ _ hE1' (sqs _ _ _ (sqok _ hE1') f1)
  have g2 := sqs _ _ _ hE2' (sqs _ _ _ (sqok _ hE2') (sqs _ _ _ (sqok _ (sqok _ hE2'))
    (sqs _ _ _ (sqok _ (sqok _ (sqok _ hE2'))) f2)))
  have k1 := fat_sound _ P.S (P.h * Par.alpha) (genOp P.B (-2)) Par.alpha t1 _ hE1 n1 (by
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ hα
    rw [show 2 * (2 * ((P.a1 : ℝ) / P.b1)) = 4 * ((P.a1 : ℝ) / P.b1) by ring]
    exact h1) g1
  have k2 := fat_sound _ P.S (P.h * Par.alpha) (genOp P.B (-1)) Par.alpha t2 _ hE2 n2 (by
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ hα
    rw [show 2 * (2 * (2 * (2 * ((P.a2 : ℝ) / P.b2)))) = 16 * ((P.a2 : ℝ) / P.b2) by ring]
    exact h2) g2
  have g21 := mulStep_sound P.S 2 P.S P.S 68 68 68 P.S P.E2 P.E1 _ _ hS hS hS rfl k2 k1 hE21
  have hsh : ‖shiftOp P.B - op (shiftTab P.B) 5‖ ≤ (((0 : ℚ)) : ℝ) := by
    unfold shiftOp; simp
  exact ⟨mulStep_sound 5 2 5 P.S 3 68 68 P.S ⟨shiftTab P.B, 0, true⟩ P.E21 _ _ (by norm_num)
    (by norm_num) hS (by ring) hsh g21 hM, k1⟩

end LatticeFracture.Period
