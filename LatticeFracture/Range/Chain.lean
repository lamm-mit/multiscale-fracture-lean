/-
The period map as a table for a general switching bond and general numbers of squarings:
phase A is the flow of the generator with stiff bonds from `ns` on, phase B that of `ns + 1`.
Generalises `Period/ChainThm` (which is the case `ns = -2`, `kA = 2`, `kB = 4`).
-/
import LatticeFracture.Period.ChainThm

namespace LatticeFracture.Range

open LatticeFracture.Cert LatticeFracture.Period

/-- Parameters of a certificate: base, scale, switching bond, numbers of squarings of the two
phases, substep times `a1/b1`, `a2/b2`, and the half-width `h` in the phase durations. -/
structure RPar where
  B : ℕ
  S : ℕ
  ns : ℤ
  kA : ℕ
  kB : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  h : ℚ

def RPar.flow1 (P : RPar) : AState :=
  expState (genTab P.B P.ns) 300 P.a1 P.b1 P.S (-26) 53 1023 68 70 Par.alpha 12

def RPar.flow2 (P : RPar) : AState :=
  expState (genTab P.B (P.ns + 1)) 300 P.a2 P.b2 P.S (-26) 53 1023 68 70 Par.alpha 12

def RPar.sqr (P : RPar) (s : AState) : AState := mulStep P.S 2 P.S P.S 68 68 68 s s

def RPar.sqrN (P : RPar) : ℕ → AState → AState
  | 0, s => s
  | k + 1, s => P.sqr (P.sqrN k s)

/-- Flow of phase A over the time `2^kA a1 / b1`, valid for times within `h` of it. -/
def RPar.E1 (P : RPar) : AState := (P.sqrN P.kA P.flow1).fat P.S (P.h * Par.alpha)

/-- Flow of phase B over the time `2^kB a2 / b2`, valid for times within `h` of it. -/
def RPar.E2 (P : RPar) : AState := (P.sqrN P.kB P.flow2).fat P.S (P.h * Par.alpha)

def RPar.E21 (P : RPar) : AState := mulStep P.S 2 P.S P.S 68 68 68 P.E2 P.E1

/-- Table of the period map (shift after the two flows) at scale `S`. -/
def RPar.M (P : RPar) : AState := mulStep 5 2 5 P.S 3 68 68 ⟨shiftTab P.B, 0, true⟩ P.E21

def RPar.okM (P : RPar) : Bool :=
  P.M.ok && decide (0 < P.S ∧ 1535 < P.B ∧ 0 ≤ P.h)

/-- The linear period map on the extended state: flow of phase A (stiff from `ns`) for the
time `t1`, flow of phase B (stiff from `ns + 1`) for the time `t2`, shift by one atom. -/
noncomputable def periodOpN (B : ℕ) (ns : ℤ) (t1 t2 : ℝ) : E →L[ℝ] E :=
  shiftOp B * (NormedSpace.exp (t2 • genOp B (ns + 1)) * NormedSpace.exp (t1 • genOp B ns))

theorem sqrN_sound (P : RPar) (hS : 0 < P.S) (A : E →L[ℝ] E) (k : ℕ) (s : AState) (t : ℝ)
    (hok : (P.sqrN k s).ok = true)
    (hX : s.ok = true → ‖NormedSpace.exp (t • A) - op s.T P.S‖ ≤ (s.err : ℝ)) :
    ‖NormedSpace.exp ((2 ^ k * t) • A) - op (P.sqrN k s).T P.S‖ ≤ ((P.sqrN k s).err : ℝ)
      ∧ s.ok = true := by
  induction k with
  | zero =>
    have e : P.sqrN 0 s = s := rfl
    rw [e] at hok ⊢
    rw [pow_zero, one_mul]
    exact ⟨hX hok, hok⟩
  | succ k ih =>
    have e : P.sqrN (k + 1) s = P.sqr (P.sqrN k s) := rfl
    rw [e] at hok ⊢
    have hk : (P.sqrN k s).ok = true := mulStep_ok_left _ _ _ _ _ _ _ _ _ hok
    obtain ⟨i1, i2⟩ := ih hk
    refine ⟨?_, i2⟩
    have e2 := exp_sq A (2 ^ k * t)
    rw [show (2 : ℝ) ^ (k + 1) * t = 2 * (2 ^ k * t) by ring, ← e2]
    exact mulStep_sound P.S 2 P.S P.S 68 68 68 P.S _ _ _ _ hS hS hS rfl i1 i1 hok

/-- **The period-map table is within the computed error of the period map**, for all phase
durations within `h` of the nominal ones.  Also the table of the phase-A flow. -/
theorem RM_sound (P : RPar) (hok : P.okM = true) (t1 t2 : ℝ)
    (h1 : |t1 - 2 ^ P.kA * ((P.a1 : ℝ) / P.b1)| ≤ P.h)
    (h2 : |t2 - 2 ^ P.kB * ((P.a2 : ℝ) / P.b2)| ≤ P.h) :
    ‖periodOpN P.B P.ns t1 t2 - op P.M.T P.S‖ ≤ (P.M.err : ℝ)
    ∧ ‖NormedSpace.exp (t1 • genOp P.B P.ns) - op P.E1.T P.S‖ ≤ (P.E1.err : ℝ) := by
  unfold RPar.okM at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hM, hS, hB, hh⟩ := hok
  have hα : (0 : ℝ) ≤ (Par.alpha : ℝ) := by unfold Par.alpha; norm_num
  have hE21 : P.E21.ok = true := mulStep_ok_right _ _ _ _ _ _ _ _ _ hM
  have hE2 : P.E2.ok = true := mulStep_ok_left _ _ _ _ _ _ _ _ _ hE21
  have hE1 : P.E1.ok = true := mulStep_ok_right _ _ _ _ _ _ _ _ _ hE21
  have hE1' := fat_ok _ _ _ hE1
  have hE2' := fat_ok _ _ _ hE2
  have g1 := sqrN_sound P hS (genOp P.B P.ns) P.kA P.flow1 _ hE1'
    (fun h => (flow_sound0 (genTab P.B P.ns) P.a1 P.b1 P.S h).1)
  have g2 := sqrN_sound P hS (genOp P.B (P.ns + 1)) P.kB P.flow2 _ hE2'
    (fun h => (flow_sound0 (genTab P.B (P.ns + 1)) P.a2 P.b2 P.S h).1)
  have n1 := (flow_sound0 (genTab P.B P.ns) P.a1 P.b1 P.S g1.2).2
  have n2 := (flow_sound0 (genTab P.B (P.ns + 1)) P.a2 P.b2 P.S g2.2).2
  have k1 := fat_sound _ P.S (P.h * Par.alpha) (genOp P.B P.ns) Par.alpha t1 _ hE1 n1 (by
    push_cast
    exact mul_le_mul_of_nonneg_right h1 hα) g1.1
  have k2 := fat_sound _ P.S (P.h * Par.alpha) (genOp P.B (P.ns + 1)) Par.alpha t2 _ hE2 n2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right h2 hα) g2.1
  have g21 := mulStep_sound P.S 2 P.S P.S 68 68 68 P.S P.E2 P.E1 _ _ hS hS hS rfl k2 k1 hE21
  have hsh : ‖shiftOp P.B - op (shiftTab P.B) 5‖ ≤ (((0 : ℚ)) : ℝ) := by
    unfold shiftOp; simp
  exact ⟨mulStep_sound 5 2 5 P.S 3 68 68 P.S ⟨shiftTab P.B, 0, true⟩ P.E21 _ _ (by norm_num)
    (by norm_num) hS (by ring) hsh g21 hM, k1⟩

end LatticeFracture.Range
