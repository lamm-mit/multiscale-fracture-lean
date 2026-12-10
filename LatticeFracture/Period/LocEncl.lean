/-
Soundness of the local sign certificate, part 2: on every substep, the linear functionals of
the state (bond strains, strain rates, second differences) lie in the intervals computed from
their Taylor coefficients in time; the checks hold along the whole period.
-/
import LatticeFracture.Period.LocSound

namespace LatticeFracture.Period

open LatticeFracture.Cert

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-! ### Linear functionals -/

/-- Value of a functional on a state. -/
noncomputable def evR (f : Fn) (z : E) : ℝ := (f.map fun pc => (pc.2 : ℝ) * z pc.1).sum

theorem evR_nil (z : E) : evR [] z = 0 := rfl

theorem evR_cons (a : ℤ × ℚ) (f : Fn) (z : E) :
    evR (a :: f) z = (a.2 : ℝ) * z a.1 + evR f z := by
  simp [evR]

theorem evR_add (f : Fn) (z w : E) : evR f (z + w) = evR f z + evR f w := by
  induction f with
  | nil => simp [evR_nil]
  | cons a f ih => rw [evR_cons, evR_cons, evR_cons, ih, E.add_apply]; ring

theorem evR_smul (f : Fn) (a : ℝ) (z : E) : evR f (a • z) = a * evR f z := by
  induction f with
  | nil => simp [evR_nil]
  | cons b f ih => rw [evR_cons, evR_cons, ih, E.smul_apply]; ring

theorem evR_sub (f : Fn) (z w : E) : evR f (z - w) = evR f z - evR f w := by
  have : z - w = z + (-1 : ℝ) • w := by simp [sub_eq_add_neg]
  rw [this, evR_add, evR_smul]; ring

theorem evR_sum (f : Fn) (g : ℕ → E) (n : ℕ) :
    evR f (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, evR f (g i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : evR f (0 : E) = evR f ((0 : ℝ) • (0 : E)) := by simp
    rw [this, evR_smul]; ring
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, evR_add, ih]

theorem L_cons (a : ℤ × ℚ) (f : Fn) : Fn.L (a :: f) = |a.2| + Fn.L f := by
  simp [Fn.L]

theorem L_nonneg (f : Fn) : 0 ≤ Fn.L f := by
  induction f with
  | nil => simp [Fn.L]
  | cons a f ih => rw [L_cons]; positivity

theorem abs_evR_le (f : Fn) (z : E) : |evR f z| ≤ (Fn.L f : ℝ) * ‖z‖ := by
  induction f with
  | nil => simp [evR_nil, Fn.L]
  | cons a f ih =>
    rw [evR_cons, L_cons]
    push_cast
    have h := E.abs_apply_le_norm z a.1
    calc |(a.2 : ℝ) * z a.1 + evR f z| ≤ |(a.2 : ℝ) * z a.1| + |evR f z| := abs_add_le _ _
      _ ≤ |(a.2 : ℝ)| * ‖z‖ + (Fn.L f : ℝ) * ‖z‖ := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ih
      _ = _ := by ring

/-! ### Taylor enclosure in time -/

theorem fn_encl (A : E →L[ℝ] E) (α D : ℝ) (hA : ‖A‖ ≤ α) (hD : D * α ≤ 1 / 4) (y yt : E)
    (ε : ℝ) (hy : ‖y - yt‖ ≤ ε) (s : ℝ) (hs0 : 0 ≤ s) (hsD : s ≤ D) (f : Fn) (q : ℕ → ℝ)
    (hq : ∀ i, q i = evR f ((A ^ i) yt) / (i.factorial : ℝ)) :
    |evR f (NormedSpace.exp (s • A) y) - q 0|
        ≤ |q 1| * D + |q 2| * D ^ 2 + |q 3| * D ^ 3 + |q 4| * D ^ 4 + |q 5| * D ^ 5
          + (Fn.L f : ℝ) * (3 / 2 * ε + ‖yt‖ / 1400000)
    ∧ ‖NormedSpace.exp (s • A) y‖ ≤ 3 / 2 * (‖yt‖ + ε) := by
  have hD0 : 0 ≤ D := le_trans hs0 hsD
  have hx : ‖s • A‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact le_trans (mul_le_mul hsD hA (norm_nonneg _) hD0) hD
  have tail := norm_exp_sub_partial_le (s • A) (N := 6) (by norm_num) hx (by norm_num)
  have hexp : ‖NormedSpace.exp (s • A)‖ ≤ 3 / 2 := by
    have := norm_exp_le_of ContinuousLinearMap.norm_id_le (s • A) hx (by norm_num)
    linarith
  set Pp : E →L[ℝ] E := ∑ i ∈ Finset.range 6, ((i.factorial : ℝ)⁻¹) • (s • A) ^ i with hP
  set R := NormedSpace.exp (s • A) - Pp with hR
  have hRn : ‖R‖ ≤ 1 / 1400000 := by
    refine le_trans tail ?_
    norm_num [Nat.factorial]
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) hy
  have hny : ‖y‖ ≤ ‖yt‖ + ε := by
    have : y = yt + (y - yt) := by abel
    rw [this]; exact le_trans (norm_add_le _ _) (by linarith)
  refine ⟨?_, ?_⟩
  swap
  · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    exact mul_le_mul hexp hny (norm_nonneg _) (by norm_num)
  have split : NormedSpace.exp (s • A) y
      = NormedSpace.exp (s • A) (y - yt) + R yt + Pp yt := by
    rw [hR]; simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
  have hPy : Pp yt = ∑ i ∈ Finset.range 6, (((i.factorial : ℝ)⁻¹) * s ^ i) • ((A ^ i) yt) := by
    rw [hP, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_smul]
  have hev : evR f (Pp yt) = ∑ i ∈ Finset.range 6, s ^ i * q i := by
    rw [hPy, evR_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [evR_smul, hq i]; ring
  have e1 : |evR f (NormedSpace.exp (s • A) (y - yt))| ≤ (Fn.L f : ℝ) * (3 / 2 * ε) := by
    refine le_trans (abs_evR_le f _) ?_
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast L_nonneg f)
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    exact mul_le_mul hexp hy (norm_nonneg _) (by norm_num)
  have e2 : |evR f (R yt)| ≤ (Fn.L f : ℝ) * (‖yt‖ / 1400000) := by
    refine le_trans (abs_evR_le f _) ?_
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast L_nonneg f)
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have := mul_le_mul_of_nonneg_right hRn (norm_nonneg yt)
    linarith
  have pw : ∀ (k : ℕ), |s ^ k * q k| ≤ |q k| * D ^ k := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 k), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsD k) (abs_nonneg _)
  rw [split, evR_add, evR_add, hev]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul]
  have b1 := abs_le.mp (pw 1)
  have b2 := abs_le.mp (pw 2)
  have b3 := abs_le.mp (pw 3)
  have b4 := abs_le.mp (pw 4)
  have b5 := abs_le.mp (pw 5)
  have c1 := abs_le.mp e1
  have c2 := abs_le.mp e2
  simp only [pow_one] at b1 ⊢
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, c1.1, c1.2,
    c2.1, c2.2]

/-! ### Covering a phase by substeps -/

theorem cover (Δ h : ℝ) (hΔ : 0 ≤ Δ) (hh : 0 ≤ h) (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ (n + 1 : ℕ) * Δ + h) : ∃ i ≤ n, ∃ s, 0 ≤ s ∧ s ≤ Δ + h ∧ t = i * Δ + s := by
  induction n with
  | zero => exact ⟨0, le_rfl, t, ht0, by simpa using ht, by simp⟩
  | succ n ih =>
    by_cases c : t ≤ (n + 1 : ℕ) * Δ + h
    · obtain ⟨i, hi, s, h1, h2, h3⟩ := ih c
      exact ⟨i, by omega, s, h1, h2, h3⟩
    · refine ⟨n + 1, le_rfl, t - (n + 1 : ℕ) * Δ, ?_, ?_, by ring⟩
      · push_cast at c ⊢; linarith
      · push_cast at ht ⊢; linarith

theorem exp_nat_smul (A : E →L[ℝ] E) (Δ : ℝ) (i : ℕ) :
    NormedSpace.exp ((i * Δ) • A) = (NormedSpace.exp (Δ • A)) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := exp_add_smul A Δ (i * Δ)
    have e' : Δ + i * Δ = ((i + 1 : ℕ) : ℝ) * Δ := by push_cast; ring
    rw [e', ih] at e
    rw [e, pow_succ']


/-! ### Exact generator powers on a window -/

theorem stL_length (ns d lo : ℤ) (W : List (ℤ × ℤ)) : (stL ns d lo W).length = W.length - 2 := by
  simp [stL, win_length]

theorem st_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (w : E) (Sc : ℝ) (hSc : 0 < Sc) (d : ℤ)
    (hw0 : w 0 = (d : ℝ) / Sc) (lo : ℤ) (W : List (ℤ × ℤ)) (e : ℝ) (hw : Appr w Sc lo W e) :
    Appr (genOp (2 ^ 256) ns w) (300 * Sc) (lo + 1) (stL ns d lo W) (437 / 100 * e) := by
  intro k hk
  have hk0 := hk
  rw [stL_length] at hk0
  have hwin : k < (win lo W).length := by rw [win_length]; omega
  have w0 := hw k (by omega)
  have w1 := hw (k + 1) (by omega)
  have w2 := hw (k + 2) (by omega)
  have i1 : lo + ((k + 1 : ℕ) : ℤ) = lo + 1 + k := by push_cast; ring
  have i2 : lo + ((k + 2 : ℕ) : ℤ) = lo + 1 + k + 1 := by push_cast; ring
  have i0 : lo + (k : ℤ) = lo + 1 + k - 1 := by ring
  rw [i1] at w1
  rw [i2] at w2
  rw [i0] at w0
  have he : 0 ≤ e := le_trans (abs_nonneg _) w0.1
  have gel : (stL ns d lo W)[k]
      = (300 * (W[k + 1]).2, cR ns (lo + 1 + k) * (W[k + 2]).1 + cD ns (lo + 1 + k) * (W[k + 1]).1
          + cL ns (lo + 1 + k) * (W[k]).1 + cO ns (lo + 1 + k) * d) := by
    simp only [stL, List.getElem_map, win_get, accN]
  rw [gel]
  constructor
  · have gu : genOp (2 ^ 256) ns w (idxOf (lo + 1 + k) 0) = w (idxOf (lo + 1 + k) 1) :=
      gen_apply_u hB hns w _
    rw [gu]
    have e1 : ((300 * (W[k + 1]).2 : ℤ) : ℝ) / (300 * Sc) = ((W[k + 1]).2 : ℝ) / Sc := by
      push_cast; field_simp
    rw [e1]
    linarith [w1.2]
  · exact acc_err hns w Sc hSc d hw0 (lo + 1 + k) _ _ _ e w0.1 w1.1 w2.1

theorem lev_length (ns S lo : ℤ) (L : List (ℤ × ℤ)) (j : ℕ) :
    (lev ns S lo L j).length = L.length - 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : lev ns S lo L (j + 1) = stL ns (if j = 0 then S else 0) (lo + j) (lev ns S lo L j) := rfl
    rw [this, stL_length, ih]; omega

theorem lsc_pos (S : ℕ) (hS : 0 < S) (j : ℕ) : 0 < lsc S j := by
  induction j with
  | zero => exact hS
  | succ j ih => show 0 < 300 * lsc S j; omega

theorem gen_pow_zero {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (y : E) (j : ℕ) :
    ((genOp (2 ^ 256) ns) ^ (j + 1)) y 0 = 0 := by
  rw [pow_succ']
  exact gen_apply_zero hB hns _

theorem lev_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S : ℕ) (hS : 0 < S) (y : E) (hy0 : y 0 = 1)
    (lo : ℤ) (L : List (ℤ × ℤ)) (e : ℝ) (hy : Appr y S lo L e) (j : ℕ) :
    Appr (((genOp (2 ^ 256) ns) ^ j) y) (lsc S j) (lo + j) (lev ns S lo L j)
      ((437 / 100) ^ j * e) := by
  induction j with
  | zero => simpa [lev, lsc] using hy
  | succ j ih =>
    have hl : lev ns S lo L (j + 1)
        = stL ns (if j = 0 then (S : ℤ) else 0) (lo + j) (lev ns S lo L j) := rfl
    have hpos : (0 : ℝ) < lsc S j := by exact_mod_cast lsc_pos S hS j
    have hw0 : ((genOp (2 ^ 256) ns) ^ j) y 0
        = ((if j = 0 then (S : ℤ) else 0 : ℤ) : ℝ) / (lsc S j : ℝ) := by
      cases j with
      | zero =>
        have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
        simp [lsc, hy0, hSr]
      | succ j => rw [gen_pow_zero hns]; simp
    have := st_sound hns _ _ hpos _ hw0 (lo + j) _ _ ih
    rw [hl]
    have c1 : lo + ((j + 1 : ℕ) : ℤ) = lo + j + 1 := by push_cast; ring
    have c2 : ((lsc S (j + 1) : ℕ) : ℝ) = 300 * (lsc S j : ℝ) := by
      show ((300 * lsc S j : ℕ) : ℝ) = _
      push_cast; rfl
    have c3 : ((genOp (2 ^ 256) ns) ^ (j + 1)) y
        = genOp (2 ^ 256) ns (((genOp (2 ^ 256) ns) ^ j) y) := by
      rw [pow_succ']; rfl
    rw [c1, c2, c3]
    refine this.mono (le_of_eq ?_)
    rw [pow_succ]; ring

/-! ### Functionals on a window -/

theorem look_sound {z : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e : ℝ} (h : Appr z Sc lo L e)
    (p : ℤ) (hp : p ≠ 0) (h1 : lo ≤ atomOf p) (h2 : atomOf p < lo + L.length) :
    |z p - (look lo L p : ℝ) / Sc| ≤ e := by
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · exact absurd rfl hp
  rw [atomOf_idxOf n c hc] at h1 h2
  have hk : (n - lo).toNat < L.length := by omega
  have hn : lo + ((n - lo).toNat : ℤ) = n := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have := h _ hk
  rw [hn] at this
  have hg : L.getD (n - lo).toNat (0, 0) = L[(n - lo).toNat] := by
    simp [List.getD_eq_getElem?_getD, hk]
  unfold look
  rw [atomOf_idxOf n c hc, compOf_idxOf n c hc, hg]
  rcases hc with rfl | rfl
  · simpa using this.1
  · simpa using this.2

theorem evL_cons (a : ℤ × ℚ) (f : Fn) (lo : ℤ) (L : List (ℤ × ℤ)) :
    evL (a :: f) lo L = a.2 * (look lo L a.1 : ℚ) + evL f lo L := by
  simp [evL]

theorem inWin_mono {f : Fn} {lo lo' : ℤ} {n n' : ℕ} (h : inWin f lo' n' = true) (h1 : lo ≤ lo')
    (h2 : lo' + n' ≤ lo + n) : inWin f lo n = true := by
  unfold inWin at *
  simp only [List.all_eq_true, decide_eq_true_eq] at *
  intro pc hpc
  obtain ⟨a, b, c⟩ := h pc hpc
  exact ⟨a, by omega, by omega⟩

theorem evL_sound {z : E} {Sc : ℝ} {lo : ℤ} {L : List (ℤ × ℤ)} {e : ℝ} (h : Appr z Sc lo L e)
    (f : Fn) (hin : inWin f lo L.length = true) :
    |evR f z - ((evL f lo L : ℚ) : ℝ) / Sc| ≤ (Fn.L f : ℝ) * e := by
  induction f with
  | nil => simp [evR_nil, evL, Fn.L]
  | cons a f ih =>
    have hin' := hin
    unfold inWin at hin'
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hin'
    obtain ⟨⟨p0, p1, p2⟩, hrest⟩ := hin'
    have ih' := ih hrest
    have lk := look_sound h a.1 p0 p1 p2
    rw [evR_cons, evL_cons, L_cons]
    push_cast
    have e1 : (a.2 : ℝ) * z a.1 + evR f z - ((a.2 : ℝ) * (look lo L a.1 : ℝ) + (evL f lo L : ℝ)) / Sc
        = (a.2 : ℝ) * (z a.1 - (look lo L a.1 : ℝ) / Sc) + (evR f z - (evL f lo L : ℝ) / Sc) := by
      ring
    rw [e1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left lk (abs_nonneg (a.2 : ℝ))
    linarith

/-- The computed Taylor coefficient is close to the true one. -/
theorem lq_close {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S : ℕ) (hS : 0 < S) (y : E) (hy0 : y 0 = 1)
    (lo : ℤ) (L : List (ℤ × ℤ)) (e : ℝ) (hy : Appr y S lo L e) (f : Fn) (j : ℕ)
    (hin : inWin f (lo + j) (L.length - 2 * j) = true) :
    |evR f (((genOp (2 ^ 256) ns) ^ j) y) / (j.factorial : ℝ) - ((lq ns S lo L f j : ℚ) : ℝ)|
      ≤ (Fn.L f : ℝ) * ((437 / 100) ^ j * e) / (j.factorial : ℝ) := by
  have lv := lev_sound hns S hS y hy0 lo L e hy j
  have hin' : inWin f (lo + j) (lev ns S lo L j).length = true := by rw [lev_length]; exact hin
  have ev := evL_sound lv f hin'
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have e1 : ((lq ns S lo L f j : ℚ) : ℝ)
      = ((evL f (lo + j) (lev ns S lo L j) : ℚ) : ℝ) / (lsc S j : ℝ) / (j.factorial : ℝ) := by
    unfold lq; push_cast; rw [div_div]
  rw [e1, ← sub_div, abs_div, abs_of_pos hf]
  exact div_le_div_of_nonneg_right ev hf.le

/-! ### All checks on one substep -/

theorem sub_appr {S : ℕ} {v : LState} {y : E} (h : Appr y S v.lo v.L v.e) (hlo : v.lo ≤ wlo) :
    Appr y S wlo v.sub v.e := by
  have := (h.drop (wlo - v.lo).toNat).take wn
  rw [Int.toNat_of_nonneg (by omega)] at this
  have e : v.lo + (wlo - v.lo) = wlo := by ring
  rwa [e] at this

theorem liv_sound {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S : ℕ) (hS : 0 < S) (D K : ℚ) (v : LState)
    (cks : List (Fn × ℚ × ℚ)) (hok : livOK ns S D K v cks = true)
    (hD : (D : ℝ) * (437 / 100) ≤ 1 / 4) (y : E) (hg : Good S v y) (s : ℝ) (hs0 : 0 ≤ s)
    (hsD : s ≤ (D : ℝ)) :
    (∀ c ∈ cks, (c.2.1 : ℝ) ≤ evR c.1 (NormedSpace.exp (s • genOp (2 ^ 256) ns) y)
        ∧ evR c.1 (NormedSpace.exp (s • genOp (2 ^ 256) ns) y) ≤ (c.2.2 : ℝ))
    ∧ ‖NormedSpace.exp (s • genOp (2 ^ 256) ns) y‖ ≤ (K : ℝ) := by
  unfold livOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlo, hlen⟩, hK⟩, hck⟩ := hok
  obtain ⟨hy0, hN, hA⟩ := hg
  have hsub := sub_appr hA hlo
  have hgen := norm_genOp_le hns
  have hD0 : (0 : ℝ) ≤ D := le_trans hs0 hsD
  have he : (0 : ℝ) ≤ v.e := by
    have := (hsub 0 (by rw [hlen]; decide)).1
    exact le_trans (abs_nonneg _) this
  have hyy : ‖y - y‖ ≤ (0 : ℝ) := by simp
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨⟨hin, l1⟩, l2⟩ := hck c hc
    set q : ℕ → ℝ := fun i => evR c.1 (((genOp (2 ^ 256) ns) ^ i) y) / (i.factorial : ℝ) with hq
    have enc := (fn_encl (genOp (2 ^ 256) ns) (437 / 100) D hgen hD y y 0 hyy s hs0 hsD c.1 q
      (fun i => rfl)).1
    set Q : ℕ → ℝ := fun j => ((lq ns S wlo v.sub c.1 j : ℚ) : ℝ) with hQ
    set Lf : ℝ := (Fn.L c.1 : ℝ) with hLf
    have hL : 0 ≤ Lf := by rw [hLf]; exact_mod_cast L_nonneg c.1
    have cl : ∀ j ≤ 5, |q j - Q j| ≤ Lf * ((437 / 100) ^ j * (v.e : ℝ)) / (j.factorial : ℝ) := by
      intro j hj
      refine lq_close hns S hS y hy0 wlo v.sub v.e hsub c.1 j ?_
      rw [hlen]
      refine inWin_mono hin (by unfold wlo; omega) ?_
      have : ((wn - 10 : ℕ) : ℤ) = 18 := rfl
      have h2 : ((wn - 2 * j : ℕ) : ℤ) = 28 - 2 * j := by unfold wn; omega
      rw [this, h2]; omega
    have pw : ∀ j : ℕ, Lf * ((437 / 100) ^ j * (v.e : ℝ)) / (j.factorial : ℝ) * (D : ℝ) ^ j
        ≤ Lf * (v.e : ℝ) * (1 / 4) ^ j / (j.factorial : ℝ) := by
      intro j
      have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
      have e1 : Lf * ((437 / 100) ^ j * (v.e : ℝ)) / (j.factorial : ℝ) * (D : ℝ) ^ j
          = Lf * (v.e : ℝ) * ((D : ℝ) * (437 / 100)) ^ j / (j.factorial : ℝ) := by
        rw [mul_pow]; ring
      rw [e1]
      apply div_le_div_of_nonneg_right _ hf.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD j) (mul_nonneg hL he)
    have tj : ∀ j ≤ 5, ∀ κ : ℝ, (1 / 4 : ℝ) ^ j / (j.factorial : ℝ) ≤ κ →
        |q j| * (D : ℝ) ^ j ≤ |Q j| * (D : ℝ) ^ j + Lf * (v.e : ℝ) * κ := by
      intro j hj κ hκ
      have a1 : |q j| ≤ |Q j| + Lf * ((437 / 100) ^ j * (v.e : ℝ)) / (j.factorial : ℝ) := by
        have := abs_sub_abs_le_abs_sub (q j) (Q j)
        linarith [cl j hj]
      have a2 := mul_le_mul_of_nonneg_right a1 (pow_nonneg hD0 j)
      have a3 : Lf * (v.e : ℝ) * (1 / 4) ^ j / (j.factorial : ℝ) ≤ Lf * (v.e : ℝ) * κ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hκ (mul_nonneg hL he)
      linarith [pw j]
    have t1 := tj 1 (by norm_num) (1 / 4) (by norm_num [Nat.factorial])
    have t2 := tj 2 (by norm_num) (1 / 32) (by norm_num [Nat.factorial])
    have t3 := tj 3 (by norm_num) (1 / 384) (by norm_num [Nat.factorial])
    have t4 := tj 4 (by norm_num) (1 / 6144) (by norm_num [Nat.factorial])
    have t5 := tj 5 (by norm_num) (1 / 122880) (by norm_num [Nat.factorial])
    have c0 : |q 0 - Q 0| ≤ Lf * (v.e : ℝ) := by
      refine le_trans (cl 0 (by norm_num)) (le_of_eq ?_)
      norm_num [Nat.factorial]
    have hvar : ((lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) : ℚ) : ℝ)
        = |Q 1| * D + |Q 2| * D ^ 2 + |Q 3| * D ^ 3 + |Q 4| * D ^ 4 + |Q 5| * D ^ 5
          + Lf * (13 / 10 * (v.e : ℝ) + (v.N : ℝ) / 1400000) := by
      unfold lvar
      push_cast
      rfl
    have l1' : (c.2.1 : ℝ) ≤ Q 0
        - ((lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) : ℚ) : ℝ) := by
      have : ((c.2.1 : ℚ) : ℝ) ≤ ((lq ns S wlo v.sub c.1 0
          - lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) : ℚ) : ℝ) := by
        exact_mod_cast l1
      rw [Rat.cast_sub] at this; exact this
    have l2' : Q 0 + ((lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) : ℚ) : ℝ)
        ≤ (c.2.2 : ℝ) := by
      have : ((lq ns S wlo v.sub c.1 0
          + lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) : ℚ) : ℝ)
          ≤ ((c.2.2 : ℚ) : ℝ) := by
        exact_mod_cast l2
      rw [Rat.cast_add] at this; exact this
    rw [hvar] at l1' l2'
    have mono : Lf * (3 / 2 * 0 + ‖y‖ / 1400000) ≤ Lf * ((v.N : ℝ) / 1400000) := by
      apply mul_le_mul_of_nonneg_left _ hL
      linarith
    have a := abs_le.mp enc
    have b0 := abs_le.mp c0
    have hLe : 0 ≤ Lf * (v.e : ℝ) := mul_nonneg hL he
    simp only [pow_one] at t1
    clear hq hQ hLf cl pw tj enc c0 hvar
    clear_value q Q Lf
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b0
    have s1 : |q 1| * (D : ℝ) + |q 2| * (D : ℝ) ^ 2 + |q 3| * (D : ℝ) ^ 3 + |q 4| * (D : ℝ) ^ 4
        + |q 5| * (D : ℝ) ^ 5 ≤ |Q 1| * (D : ℝ) + |Q 2| * (D : ℝ) ^ 2 + |Q 3| * (D : ℝ) ^ 3
        + |Q 4| * (D : ℝ) ^ 4 + |Q 5| * (D : ℝ) ^ 5 + Lf * (v.e : ℝ) * (3 / 10) := by
      linarith
    have s2 : Lf * (13 / 10 * (v.e : ℝ) + (v.N : ℝ) / 1400000)
        = Lf * (v.e : ℝ) * (13 / 10) + Lf * ((v.N : ℝ) / 1400000) := by ring
    rw [s2] at l1' l2'
    generalize hX : evR c.1 (NormedSpace.exp (s • genOp (2 ^ 256) ns) y) = X
    have a1' : -(|q 1| * (D : ℝ) + |q 2| * (D : ℝ) ^ 2 + |q 3| * (D : ℝ) ^ 3 + |q 4| * (D : ℝ) ^ 4
        + |q 5| * (D : ℝ) ^ 5 + Lf * (3 / 2 * 0 + ‖y‖ / 1400000)) ≤ X - q 0 := by
      rw [← hX]; exact a1
    have a2' : X - q 0 ≤ |q 1| * (D : ℝ) + |q 2| * (D : ℝ) ^ 2 + |q 3| * (D : ℝ) ^ 3
        + |q 4| * (D : ℝ) ^ 4 + |q 5| * (D : ℝ) ^ 5 + Lf * (3 / 2 * 0 + ‖y‖ / 1400000) := by
      rw [← hX]; exact a2
    constructor
    · linarith
    · linarith
  · have nb := (fn_encl (genOp (2 ^ 256) ns) (437 / 100) D hgen hD y y 0 hyy s hs0 hsD []
      (fun i => evR [] (((genOp (2 ^ 256) ns) ^ i) y) / (i.factorial : ℝ)) (fun i => rfl)).2
    have hK' : (3 / 2 : ℝ) * (v.N : ℝ) ≤ (K : ℝ) := by
      have : (((3 / 2 * v.N : ℚ)) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      push_cast at this; exact this
    refine le_trans nb ?_
    linarith

end LatticeFracture.Period
