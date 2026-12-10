/-
Soundness of the local sign certificate, part 1: the integer window lists follow the lattice
flow.  `Appr z Sc lo L e` says that the list `L` holds the components of the state `z` on the
atoms `lo, lo + 1, …` at scale `Sc`, up to `e`.
-/
import LatticeFracture.Period.LocDefs
import LatticeFracture.Period.SwitchPert

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-! ### Window lists -/

theorem win_length (lo : ℤ) (W : List (ℤ × ℤ)) : (win lo W).length = W.length - 2 := by
  simp only [win, List.length_zipWith, List.length_range, List.length_drop]
  omega

theorem win_get (lo : ℤ) (W : List (ℤ × ℤ)) (k : ℕ) (h : k < (win lo W).length) :
    (win lo W)[k] = (lo + 1 + (k : ℤ),
      W[k]'(by rw [win_length] at h; omega), W[k + 1]'(by rw [win_length] at h; omega),
      W[k + 2]'(by rw [win_length] at h; omega)) := by
  simp only [win, List.getElem_zipWith, List.getElem_range, List.getElem_drop]
  simp [add_comm]

/-- The list holds the state on a window, up to `e`. -/
def Appr (z : E) (Sc : ℝ) (lo : ℤ) (L : List (ℤ × ℤ)) (e : ℝ) : Prop :=
  ∀ (k : ℕ) (h : k < L.length),
    |z (idxOf (lo + k) 0) - (L[k].1 : ℝ) / Sc| ≤ e ∧ |z (idxOf (lo + k) 1) - (L[k].2 : ℝ) / Sc| ≤ e

theorem Appr.mono {z : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e e' : ℝ} (h : Appr z Sc lo L e)
    (he : e ≤ e') : Appr z Sc lo L e' :=
  fun k hk => ⟨le_trans (h k hk).1 he, le_trans (h k hk).2 he⟩

theorem Appr.drop {z : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e : ℝ} (h : Appr z Sc lo L e)
    (d : ℕ) : Appr z Sc (lo + d) (L.drop d) e := by
  intro k hk
  have hk' : d + k < L.length := by rw [List.length_drop] at hk; omega
  have := h (d + k) hk'
  rw [List.getElem_drop]
  have e1 : lo + ((d + k : ℕ) : ℤ) = lo + d + k := by push_cast; ring
  rw [e1] at this
  exact this

theorem Appr.take {z : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e : ℝ} (h : Appr z Sc lo L e)
    (n : ℕ) : Appr z Sc lo (L.take n) e := by
  intro k hk
  have hk' : k < L.length := by rw [List.length_take] at hk; omega
  rw [List.getElem_take]
  exact h k hk'

theorem Appr.pert {z z' : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e d : ℝ}
    (h : Appr z Sc lo L e) (hd : ‖z' - z‖ ≤ d) : Appr z' Sc lo L (e + d) := by
  intro k hk
  have b : ∀ p, |z' p - z p| ≤ d := fun p =>
    le_trans (E.abs_apply_le_norm (z' - z) p) hd
  obtain ⟨h1, h2⟩ := h k hk
  constructor
  · have := b (idxOf (lo + k) 0)
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, h1.1, h1.2]
  · have := b (idxOf (lo + k) 1)
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, h2.1, h2.2]

/-! ### Rounded division -/

theorem floor_div_err (x m : ℤ) (hm : 0 < m) :
    |(x : ℝ) / m - ((x / m : ℤ) : ℝ)| ≤ 1 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (x / m) * m ≤ x := Int.ediv_mul_le x hm.ne'
  have h2 : x < (x / m + 1) * m := Int.lt_ediv_add_one_mul_self x hm
  have h1r : ((x / m : ℤ) : ℝ) * m ≤ x := by exact_mod_cast h1
  have h2r : (x : ℝ) < (((x / m : ℤ) : ℝ) + 1) * m := by exact_mod_cast h2
  have a : ((x / m : ℤ) : ℝ) ≤ (x : ℝ) / m := by rw [le_div_iff₀ hmr]; exact h1r
  have b : (x : ℝ) / m < ((x / m : ℤ) : ℝ) + 1 := by rw [div_lt_iff₀ hmr]; exact h2r
  rw [abs_le]; constructor <;> linarith

theorem cR_abs (ns n : ℤ) : |(cR ns n : ℝ)| ≤ 180 := by
  unfold cR; split_ifs <;> norm_num
theorem cD_abs (ns n : ℤ) : |(cD ns n : ℝ)| ≤ 630 := by
  unfold cD; split_ifs <;> norm_num
theorem cL_abs (ns n : ℤ) : |(cL ns n : ℝ)| ≤ 500 := by
  unfold cL; split_ifs <;> norm_num

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-- The acceleration computed from a window list. -/
theorem acc_err {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (w : E) (Sc : ℝ) (hSc : 0 < Sc) (d : ℤ)
    (hw0 : w 0 = (d : ℝ) / Sc) (n : ℤ) (wl wm wr : ℤ) (e : ℝ)
    (hl : |w (idxOf (n - 1) 0) - (wl : ℝ) / Sc| ≤ e) (hm : |w (idxOf n 0) - (wm : ℝ) / Sc| ≤ e)
    (hr : |w (idxOf (n + 1) 0) - (wr : ℝ) / Sc| ≤ e) :
    |genOp (2 ^ 256) ns w (idxOf n 1)
      - ((cR ns n * wr + cD ns n * wm + cL ns n * wl + cO ns n * d : ℤ) : ℝ) / (300 * Sc)|
      ≤ 437 / 100 * e := by
  have he : 0 ≤ e := le_trans (abs_nonneg _) hl
  have g := gen_apply_v hB hns w n
  have g' : genOp (2 ^ 256) ns w (idxOf n 1) = _ := g
  rw [g', hw0]
  push_cast
  have e1 : (cR ns n : ℝ) / 300 * w (idxOf (n + 1) 0) + (cD ns n : ℝ) / 300 * w (idxOf n 0)
      + (cL ns n : ℝ) / 300 * w (idxOf (n - 1) 0) + (cO ns n : ℝ) / 300 * ((d : ℝ) / Sc)
      - ((cR ns n : ℝ) * wr + (cD ns n : ℝ) * wm + (cL ns n : ℝ) * wl + (cO ns n : ℝ) * d)
        / (300 * Sc)
      = (cR ns n : ℝ) / 300 * (w (idxOf (n + 1) 0) - (wr : ℝ) / Sc)
        + (cD ns n : ℝ) / 300 * (w (idxOf n 0) - (wm : ℝ) / Sc)
        + (cL ns n : ℝ) / 300 * (w (idxOf (n - 1) 0) - (wl : ℝ) / Sc) := by
    field_simp; ring
  rw [e1]
  have t : ∀ (c x B : ℝ), |c| ≤ B → |x| ≤ e → |c / 300 * x| ≤ B / 300 * e := by
    intro c x B hc hx
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 300)]
    exact mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num)) hx (abs_nonneg _)
      (div_nonneg (le_trans (abs_nonneg c) hc) (by norm_num))
  have t1 := t _ _ 180 (cR_abs ns n) hr
  have t2 := t _ _ 630 (cD_abs ns n) hm
  have t3 := t _ _ 500 (cL_abs ns n) hl
  calc _ ≤ _ + _ + _ := abs_add_three _ _ _
    _ ≤ 437 / 100 * e := by linarith

/-! ### One Horner step -/

theorem adv_length (ns S a bm lo : ℤ) (Ys W : List (ℤ × ℤ)) :
    (advL ns S a bm lo Ys W).length = min Ys.length (W.length - 2) := by
  simp [advL, win_length]

theorem adv_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S : ℕ) (hS : 0 < S) (a bm : ℤ)
    (ha : 0 ≤ a) (hbm : 0 < bm) (lo : ℤ) (Ys W : List (ℤ × ℤ)) (y w : E) (ey ew : ℝ)
    (hy : Appr y S (lo + 1) Ys ey) (hw : Appr w S lo W ew) (hw0 : w 0 = 1) :
    Appr (y + ((a : ℝ) / bm) • genOp (2 ^ 256) ns w) S (lo + 1)
      (advL ns S a bm lo Ys W) (ey + (a : ℝ) / bm * (437 / 100) * ew + 1 / S) := by
  intro k hk
  have hk0 := hk
  rw [adv_length] at hk0
  have hkY : k < Ys.length := by omega
  have hkW : k + 2 < W.length := by omega
  have hwin : k < (win lo W).length := by rw [win_length]; omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hbr : (0 : ℝ) < bm := by exact_mod_cast hbm
  have har : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hc : (0 : ℝ) ≤ (a : ℝ) / bm := by positivity
  obtain ⟨y1, y2⟩ := hy k hkY
  have w0 := hw k (by omega)
  have w1 := hw (k + 1) (by omega)
  have w2 := hw (k + 2) (by omega)
  have i1 : lo + ((k + 1 : ℕ) : ℤ) = lo + 1 + k := by push_cast; ring
  have i2 : lo + ((k + 2 : ℕ) : ℤ) = lo + 1 + k + 1 := by push_cast; ring
  have i0 : lo + (k : ℤ) = lo + 1 + k - 1 := by ring
  rw [i1] at w1
  rw [i2] at w2
  rw [i0] at w0
  have hew : 0 ≤ ew := le_trans (abs_nonneg _) w0.1
  have gel : (advL ns S a bm lo Ys W)[k]
      = ((Ys[k]).1 + a * (W[k + 1]).2 / bm,
        (Ys[k]).2 + a * (cR ns (lo + 1 + k) * (W[k + 2]).1 + cD ns (lo + 1 + k) * (W[k + 1]).1
          + cL ns (lo + 1 + k) * (W[k]).1 + cO ns (lo + 1 + k) * S) / (300 * bm)) := by
    simp only [advL, List.getElem_zipWith, win_get, accN]
  rw [gel]
  have hw0' : w 0 = ((S : ℤ) : ℝ) / (S : ℝ) := by
    rw [hw0]; push_cast; field_simp
  have acc := acc_err hns w S hSr S hw0' (lo + 1 + k) _ _ _ ew w0.1 w1.1 w2.1
  constructor
  · simp only [E.add_apply, E.smul_apply]
    have gu : genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 0) = w (idxOf (lo + 1 + k) 1) :=
      gen_apply_u hB hns w _
    rw [gu]
    have fl := floor_div_err (a * (W[k + 1]).2) bm hbm
    push_cast at fl ⊢
    have e1 : y (idxOf (lo + 1 + k) 0) + (a : ℝ) / bm * w (idxOf (lo + 1 + k) 1)
        - (((Ys[k]).1 : ℝ) + ((a * (W[k + 1]).2 / bm : ℤ) : ℝ)) / S
        = (y (idxOf (lo + 1 + k) 0) - ((Ys[k]).1 : ℝ) / S)
          + (a : ℝ) / bm * (w (idxOf (lo + 1 + k) 1) - ((W[k + 1]).2 : ℝ) / S)
          + ((a : ℝ) * ((W[k + 1]).2 : ℝ) / bm - ((a * (W[k + 1]).2 / bm : ℤ) : ℝ)) / S := by
      field_simp; ring
    rw [e1]
    have t2 : |(a : ℝ) / bm * (w (idxOf (lo + 1 + k) 1) - ((W[k + 1]).2 : ℝ) / S)|
        ≤ (a : ℝ) / bm * (437 / 100) * ew := by
      rw [abs_mul, abs_of_nonneg hc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc
      linarith [w1.2]
    have t3 : |((a : ℝ) * ((W[k + 1]).2 : ℝ) / bm - ((a * (W[k + 1]).2 / bm : ℤ) : ℝ)) / S|
        ≤ 1 / S := by
      rw [abs_div, abs_of_pos hSr]
      exact div_le_div_of_nonneg_right fl hSr.le
    refine le_trans (abs_add_three _ _ _) ?_
    linarith
  · simp only [E.add_apply, E.smul_apply]
    set N : ℤ := cR ns (lo + 1 + k) * (W[k + 2]).1 + cD ns (lo + 1 + k) * (W[k + 1]).1
          + cL ns (lo + 1 + k) * (W[k]).1 + cO ns (lo + 1 + k) * S with hN
    have fl := floor_div_err (a * N) (300 * bm) (by positivity)
    push_cast at fl
    have e1 : y (idxOf (lo + 1 + k) 1) + (a : ℝ) / bm * genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 1)
        - (((Ys[k]).2 + a * N / (300 * bm) : ℤ) : ℝ) / S
        = (y (idxOf (lo + 1 + k) 1) - ((Ys[k]).2 : ℝ) / S)
          + (a : ℝ) / bm * (genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 1) - (N : ℝ) / (300 * S))
          + ((a : ℝ) * (N : ℝ) / (300 * bm) - ((a * N / (300 * bm) : ℤ) : ℝ)) / S := by
      generalize genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 1) = g
      push_cast; field_simp; ring
    rw [e1]
    have t2 : |(a : ℝ) / bm * (genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 1) - (N : ℝ) / (300 * S))|
        ≤ (a : ℝ) / bm * (437 / 100) * ew := by
      rw [abs_mul, abs_of_nonneg hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left acc hc
    have t3 : |((a : ℝ) * (N : ℝ) / (300 * bm) - ((a * N / (300 * bm) : ℤ) : ℝ)) / S|
        ≤ 1 / S := by
      rw [abs_div, abs_of_pos hSr]
      exact div_le_div_of_nonneg_right fl hSr.le
    refine le_trans (abs_add_three _ _ _) ?_
    linarith

/-! ### The Horner recursion -/

theorem hpoly_succ_apply (A : E →L[ℝ] E) (Δ : ℝ) (J i : ℕ) (y : E) :
    hpoly (Δ • A) J (i + 1) y
      = y + (Δ / ((J - i : ℕ) : ℝ)) • A (hpoly (Δ • A) J i y) := by
  have e : hpoly (Δ • A) J (i + 1)
      = 1 + (((J - i : ℕ) : ℝ)⁻¹) • ((Δ • A) * hpoly (Δ • A) J i) := rfl
  rw [e]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, smul_smul]
  rw [inv_mul_eq_div]

theorem hpoly_apply_zero {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (Δ : ℝ) (J i : ℕ) (y : E) :
    hpoly (Δ • genOp (2 ^ 256) ns) J i y 0 = y 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [hpoly_succ_apply, E.add_apply, E.smul_apply]
    have : genOp (2 ^ 256) ns (hpoly (Δ • genOp (2 ^ 256) ns) J i y) 0 = 0 :=
      gen_apply_zero hB hns _
    rw [this]; ring

theorem hor_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S : ℕ) (hS : 0 < S) (a b : ℕ) (hb : 0 < b)
    (J : ℕ) (lo0 : ℤ) (Y : List (ℤ × ℤ)) (y : E) (e : ℚ) (hy : Appr y S lo0 Y e) (hy0 : y 0 = 1) :
    ∀ (k i : ℕ) (W : List (ℤ × ℤ)), k + i = J →
      Appr (hpoly (((a : ℝ) / b) • genOp (2 ^ 256) ns) J i y) S (lo0 + i) W
        ((herr e ((a : ℚ) / b * Lalpha) (1 / S) J i : ℚ) : ℝ) →
      Appr (hpoly (((a : ℝ) / b) • genOp (2 ^ 256) ns) J J y) S (lo0 + J)
        (horL ns S a b Y k i (lo0 + i) W) ((herr e ((a : ℚ) / b * Lalpha) (1 / S) J J : ℚ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro i W hi hW
    have : i = J := by omega
    subst this
    exact hW
  | succ k ih =>
    intro i W hi hW
    have hstep : horL ns S a b Y (k + 1) i (lo0 + i) W
        = horL ns S a b Y k (i + 1) (lo0 + i + 1)
          (advL ns S a ((b : ℤ) * ((k + 1 : ℕ) : ℤ)) (lo0 + i) (Y.drop (i + 1)) W) := rfl
    rw [hstep]
    have ci : lo0 + ((i + 1 : ℕ) : ℤ) = lo0 + i + 1 := by push_cast; ring
    have hyd : Appr y S (lo0 + i + 1) (Y.drop (i + 1)) e := by
      have := hy.drop (i + 1)
      rwa [ci] at this
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have hSr : (0 : ℝ) < S := by exact_mod_cast hS
    have key := adv_sound hns S hS (a : ℤ) ((b : ℤ) * ((k + 1 : ℕ) : ℤ)) (by positivity)
      (by positivity) (lo0 + i) (Y.drop (i + 1)) W y _ e _ hyd hW
      (by rw [hpoly_apply_zero hns]; exact hy0)
    have hJi : J - i = k + 1 := by omega
    have ez : hpoly (((a : ℝ) / b) • genOp (2 ^ 256) ns) J (i + 1) y
        = y + (((a : ℤ) : ℝ) / (((b : ℤ) * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ))
          • genOp (2 ^ 256) ns (hpoly (((a : ℝ) / b) • genOp (2 ^ 256) ns) J i y) := by
      rw [hpoly_succ_apply, hJi]
      congr 2
      push_cast
      rw [div_div]
    rw [← ez] at key
    have := ih (i + 1) _ (by omega) (by
      rw [ci]
      refine key.mono (le_of_eq ?_)
      have he : herr e ((a : ℚ) / b * Lalpha) (1 / S) J (i + 1)
          = e + (a : ℚ) / b * Lalpha / ((J - i : ℕ) : ℚ)
            * herr e ((a : ℚ) / b * Lalpha) (1 / S) J i + 1 / S := rfl
      rw [he, hJi]
      unfold Lalpha
      push_cast
      field_simp)
    rwa [ci] at this

/-! ### One time step -/

theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have h2 := Int.lt_ediv_add_one_mul_self (q.num * 10 ^ 30) hd
  have hdq : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hn : q * q.den = q.num := Rat.mul_den_eq_num q
  have h2q : ((q.num * 10 ^ 30 : ℤ) : ℚ)
      < ((q.num * 10 ^ 30 / q.den + 1 : ℤ) : ℚ) * (q.den : ℚ) := by exact_mod_cast h2
  have e : q * 10 ^ 30 * q.den = ((q.num * 10 ^ 30 : ℤ) : ℚ) := by
    push_cast; rw [← hn]; ring
  rw [le_div_iff₀ (by norm_num)]
  rw [← e] at h2q
  exact le_of_lt (lt_of_mul_lt_mul_right h2q hdq.le)

/-- The state of the certificate describes the lattice state `y`. -/
def Good (S : ℕ) (v : LState) (y : E) : Prop :=
  y 0 = 1 ∧ ‖y‖ ≤ (v.N : ℝ) ∧ Appr y S v.lo v.L v.e

theorem next_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S a b : ℕ) (hS : 0 < S) (hb : 0 < b)
    (hr : (a : ℝ) / b * (437 / 100) ≤ 1 / 4) (v : LState) (y : E) (h : Good S v y) :
    Good S (v.next ns S a b) (NormedSpace.exp (((a : ℝ) / b) • genOp (2 ^ 256) ns) y) := by
  obtain ⟨h0, hN, hA⟩ := h
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hΔ : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have hgen := norm_genOp_le hns
  set A := genOp (2 ^ 256) ns with hAdef
  set r : ℝ := (a : ℝ) / b * (437 / 100) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hx : ‖((a : ℝ) / b) • A‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔ]
    exact mul_le_mul_of_nonneg_left hgen hΔ
  have hN0 : (0 : ℝ) ≤ v.N := le_trans (norm_nonneg _) hN
  refine ⟨?_, ?_, ?_⟩
  · rw [hAdef, exp_apply_zero hB hns]; exact h0
  · have h1 := norm_exp_sub_one_sub_le (((a : ℝ) / b) • A) hx (by linarith)
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hexp : ‖NormedSpace.exp (((a : ℝ) / b) • A)‖ ≤ 1 + r + r ^ 2 := by
      have e : NormedSpace.exp (((a : ℝ) / b) • A)
          = 1 + ((a : ℝ) / b) • A + (NormedSpace.exp (((a : ℝ) / b) • A) - 1 - ((a : ℝ) / b) • A) := by
        abel
      rw [e]
      refine le_trans (norm_add₃_le) ?_
      linarith
    have l := le_rup ((1 + (a : ℚ) / b * Lalpha + ((a : ℚ) / b * Lalpha) ^ 2) * v.N)
    have l' : (((1 + (a : ℚ) / b * Lalpha + ((a : ℚ) / b * Lalpha) ^ 2) * v.N : ℚ) : ℝ)
        ≤ ((v.next ns S a b).N : ℝ) := by exact_mod_cast l
    unfold Lalpha at l'
    push_cast at l'
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    refine le_trans (mul_le_mul hexp hN (norm_nonneg _) (by positivity)) ?_
    exact l'
  · have hor := hor_sound hns S hS a b hb LJ v.lo v.L y v.e hA h0 LJ 0 v.L (by simp) (by
      have : hpoly (((a : ℝ) / b) • genOp (2 ^ 256) ns) LJ 0 y = y := rfl
      rw [this]
      simpa [herr] using hA)
    have tail := norm_exp_sub_partial_le (((a : ℝ) / b) • A) (N := LJ + 1) (by norm_num) hx
      (by unfold LJ; push_cast; linarith)
    rw [← hpoly_top] at tail
    have hd : ‖NormedSpace.exp (((a : ℝ) / b) • A) y - hpoly (((a : ℝ) / b) • A) LJ LJ y‖
        ≤ 2 * r ^ (LJ + 1) / (LJ + 1).factorial * (v.N : ℝ) := by
      have := ContinuousLinearMap.le_opNorm
        (NormedSpace.exp (((a : ℝ) / b) • A) - hpoly (((a : ℝ) / b) • A) LJ LJ) y
      rw [ContinuousLinearMap.sub_apply] at this
      refine le_trans this ?_
      exact mul_le_mul tail hN (norm_nonneg _) (by positivity)
    simp only [Nat.cast_zero, add_zero] at hor
    have ap := hor.pert hd
    show Appr _ _ (v.lo + (LJ : ℕ)) (horL ns S a b v.L LJ 0 v.lo v.L) _
    refine ap.mono ?_
    have l := le_rup (herr v.e ((a : ℚ) / b * Lalpha) (1 / S) LJ LJ
      + 2 * ((a : ℚ) / b * Lalpha) ^ (LJ + 1) / (LJ + 1).factorial * v.N)
    have l' : ((herr v.e ((a : ℚ) / b * Lalpha) (1 / S) LJ LJ
      + 2 * ((a : ℚ) / b * Lalpha) ^ (LJ + 1) / (LJ + 1).factorial * v.N : ℚ) : ℝ)
        ≤ ((v.next ns S a b).e : ℝ) := by exact_mod_cast l
    rw [Rat.cast_add] at l'
    refine le_trans (le_of_eq ?_) l'
    congr 1
    unfold Lalpha
    push_cast
    rfl

theorem chain_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S a b : ℕ) (hS : 0 < S) (hb : 0 < b)
    (hr : (a : ℝ) / b * (437 / 100) ≤ 1 / 4) (v : LState) (y : E) (h : Good S v y) (i : ℕ) :
    Good S (LState.chain ns S a b v i)
      ((NormedSpace.exp (((a : ℝ) / b) • genOp (2 ^ 256) ns) ^ i) y) := by
  induction i with
  | zero => simpa [LState.chain] using h
  | succ i ih =>
    rw [pow_succ']
    exact next_sound hns S a b hS hb hr _ _ ih

end LatticeFracture.Period
