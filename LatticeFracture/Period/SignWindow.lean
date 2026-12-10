/-
The certified window: on the periodic orbit of every switch time of the bracket, the checked
inequalities for the bond strains hold at all times of the period.
-/
import LatticeFracture.Period.LocCert
import LatticeFracture.Period.CertS
import LatticeFracture.Period.Assemble

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Strain of bond `n` in a weighted state. -/
noncomputable def eZ (z : E) (n : ℤ) : ℝ :=
  (3 / 5 : ℝ) ^ (n + 1) * z (idxOf (n + 1) 0) - (3 / 5 : ℝ) ^ n * z (idxOf n 0)

/-- Strain rate of bond `n`. -/
noncomputable def dZ (z : E) (n : ℤ) : ℝ :=
  (3 / 5 : ℝ) ^ (n + 1) * z (idxOf (n + 1) 1) - (3 / 5 : ℝ) ^ n * z (idxOf n 1)

/-- Second difference of the displacements at atom `n`. -/
noncomputable def ddZ (z : E) (n : ℤ) : ℝ :=
  (3 / 5 : ℝ) ^ (n + 1) * z (idxOf (n + 1) 0) - 2 * ((3 / 5 : ℝ) ^ n * z (idxOf n 0))
    + (3 / 5 : ℝ) ^ (n - 1) * z (idxOf (n - 1) 0)

theorem wq_cast (n : ℤ) : ((wq n : ℚ) : ℝ) = (3 / 5 : ℝ) ^ n := by
  unfold wq
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hk
    have : (- -(k : ℤ)).toNat = k := by simp
    rw [this, zpow_neg, zpow_natCast, ← inv_pow]
    push_cast
    norm_num

theorem evR_eF (n : ℤ) (z : E) : evR (eF n) z = eZ z n := by
  simp only [eF, evR, List.map, List.sum_cons, List.sum_nil, Rat.cast_neg, wq_cast, eZ]
  ring

theorem evR_dF (n : ℤ) (z : E) : evR (dF n) z = dZ z n := by
  simp only [dF, evR, List.map, List.sum_cons, List.sum_nil, Rat.cast_neg, wq_cast, dZ]
  ring

theorem evR_ddF (n : ℤ) (z : E) : evR (ddF n) z = ddZ z n := by
  simp only [ddF, evR, List.map, List.sum_cons, List.sum_nil, Rat.cast_neg, Rat.cast_mul,
    Rat.cast_ofNat, wq_cast, ddZ]
  ring

/-- What the checks say. -/
structure Win (z : E) : Prop where
  stiff : ∀ m : ℤ, -1 ≤ m → m ≤ 11 → eZ z m ≤ 1
  rate : 0 ≤ dZ z (-2)
  soft : 103 / 100 ≤ eZ z (-3)
  dd4 : |ddZ z (-4)| ≤ 1 / 50
  dd3 : |ddZ z (-3)| ≤ 1 / 50
  bound : ‖z‖ ≤ 250

theorem Pchk.win {z : E} (h : Pchk z) : Win z := by
  obtain ⟨hc, hn⟩ := h
  have st : ∀ m : ℤ, (eF m, (-1000 : ℚ), (1 : ℚ)) ∈ checks → eZ z m ≤ 1 := by
    intro m hm
    have := (hc _ hm).2
    rw [evR_eF] at this
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, hn⟩
  · intro m h1 h2
    have : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8
        ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact st _ (by simp [checks])
  · have := (hc (dF (-2), 0, 1000) (by simp [checks])).1
    rw [evR_dF] at this
    simpa using this
  · have := (hc (eF (-3), 103 / 100, 1000) (by simp [checks])).1
    rw [evR_eF] at this
    have e : (((103 / 100 : ℚ)) : ℝ) = 103 / 100 := by norm_num
    rwa [e] at this
  · have := hc (ddF (-4), -1 / 50, 1 / 50) (by simp [checks])
    rw [evR_ddF] at this
    rw [abs_le]
    have e1 : (((-1 / 50 : ℚ)) : ℝ) = -(1 / 50) := by norm_num
    have e2 : (((1 / 50 : ℚ)) : ℝ) = 1 / 50 := by norm_num
    rw [e1, e2] at this
    exact this
  · have := hc (ddF (-3), -1 / 50, 1 / 50) (by simp [checks])
    rw [evR_ddF] at this
    rw [abs_le]
    have e1 : (((-1 / 50 : ℚ)) : ℝ) = -(1 / 50) := by norm_num
    have e2 : (((1 / 50 : ℚ)) : ℝ) = 1 / 50 := by norm_num
    rw [e1, e2] at this
    exact this

variable {τ : ℝ}

/-- The approximate fixed point is within `10⁻¹²` of the periodic orbit. -/
theorem xstar_close (h1 : τm ≤ τ) (h2 : τ ≤ τp) :
    ‖xstar τ - op Vc (2 ^ 64) one‖ ≤ 1 / 10 ^ 12 := by
  have hc := Cc0_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  have g1 : |τc - 4 * (((Cc0.P.a1 : ℕ) : ℝ) / ((Cc0.P.b1 : ℕ) : ℝ))| ≤ ((Cc0.P.h : ℚ) : ℝ) := by
    show |τc - 4 * (((2230450067886 : ℕ) : ℝ) / ((4 * 10 ^ 13 : ℕ) : ℝ))| ≤ ((0 : ℚ) : ℝ)
    unfold τc; norm_num
  have g2 : |20 / 19 - τc - 16 * (((Cc0.P.a2 : ℕ) : ℝ) / ((Cc0.P.b2 : ℕ) : ℝ))|
      ≤ ((Cc0.P.h : ℚ) : ℝ) := by
    show |20 / 19 - τc - 16 * (((157621448710166 : ℕ) : ℝ) / ((19 * 10 ^ 13 * 16 : ℕ) : ℝ))|
      ≤ ((0 : ℚ) : ℝ)
    unfold τc; norm_num
  have hδ : |τ - τc| ≤ (((2 / 10 ^ 10 : ℚ)) : ℝ) := by
    unfold τc; push_cast; rw [abs_le]; constructor <;> linarith
  have := (point_sound_bracket Cc0 (2 / 10 ^ 10) hc.1 τc τ (in_Q0 h1 h2)
    (by unfold τc; norm_num) (by unfold τc; norm_num) g1 g2 hδ).2
  have he : ((Cc0.epsB (2 / 10 ^ 10) : ℚ) : ℝ) ≤ (((1 / 10 ^ 12 : ℚ)) : ℝ) := by
    exact_mod_cast hc.2
  push_cast at he
  exact le_trans this he

/-- **The checks hold on the whole periodic orbit.** -/
theorem window (h1 : τm ≤ τ) (h2 : τ ≤ τp) :
    (∀ t, 0 ≤ t → t ≤ τ → Win (XA τ t)) ∧ (∀ t, τ ≤ t → t ≤ 20 / 19 → Win (XB τ t)) := by
  have hQ := in_Q0 h1 h2
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  have hx : ‖xstar τ - op Cs.V Cs.S one‖ ≤ ((Cs.eps0 : ℚ) : ℝ) := by
    have := xstar_close h1 h2
    show ‖xstar τ - op Vc (2 ^ 64) one‖ ≤ (((1 / 10 ^ 12 : ℚ)) : ℝ)
    push_cast
    exact this
  have hτ : |τ - 4 * (((Cs.a1 : ℕ) : ℝ) / ((Cs.b1 : ℕ) : ℝ))| ≤ ((Cs.h : ℚ) : ℝ) := by
    show |τ - 4 * (((2230450067886 : ℕ) : ℝ) / ((4 * 10 ^ 13 : ℕ) : ℝ))|
      ≤ (((2 / 10 ^ 10 : ℚ)) : ℝ)
    push_cast; rw [abs_le]; constructor <;> linarith
  have hT : (20 : ℝ) / 19 - 4 * (((Cs.a1 : ℕ) : ℝ) / ((Cs.b1 : ℕ) : ℝ))
      = 16 * (((Cs.a2 : ℕ) : ℝ) / ((Cs.b2 : ℕ) : ℝ)) := by
    show (20 : ℝ) / 19 - 4 * (((2230450067886 : ℕ) : ℝ) / ((4 * 10 ^ 13 : ℕ) : ℝ))
      = 16 * (((157621448710166 : ℕ) : ℝ) / ((19 * 10 ^ 13 * 16 : ℕ) : ℝ))
    norm_num
  obtain ⟨pa, pb⟩ := cert_sound Cs Cs_ok (xstar τ) (xstar_zero hQ) hx τ hτ hT
  refine ⟨fun t ht0 ht => (pa t ht0 ht).win, fun t ht0 ht => ?_⟩
  have := pb (t - τ) (by linarith) (by linarith)
  exact this.win

end LatticeFracture.Period
