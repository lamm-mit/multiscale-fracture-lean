/-
Sign conditions on a box of periods.  The sign certificate is run with tightened thresholds
at a reference vector; the checked properties are stable under perturbations of the state, and
the orbit at a nearby period and switch time stays close to the reference trajectory when
both are compared at the same time (the change of the switch time only enters at second
order, through the strain of the switching bond minus the threshold).
-/
import LatticeFracture.Range.Exists
import LatticeFracture.Range.Near

namespace LatticeFracture.Cert

/-- Tighten every check by `μ` times the norm of its functional. -/
def tighten (μ : ℚ) (cks : List (Fn × ℚ × ℚ)) : List (Fn × ℚ × ℚ) :=
  cks.map fun c => (c.1, c.2.1 + μ * c.1.L, c.2.2 - μ * c.1.L)

/-- The sign certificate for a general list of checks and norm bound `K`. -/
def RSCert.okG (c : RSCert) (cks : List (Fn × ℚ × ℚ)) (K : ℚ) : Bool :=
  c.V.vecOK PCert.MV && decide (0 < c.S ∧ 0 < c.b1 ∧ 0 < c.b2 ∧ 0 ≤ c.h)
    && decide (c.h * Lalpha ≤ 1 / 2)
    && decide ((c.a1 : ℚ) / c.b1 + c.h ≤ SCert.D1) && decide ((c.a2 : ℚ) / c.b2 + c.h ≤ SCert.D2)
    && decide (0 < c.nA ∧ 0 < c.nB)
    && ((List.range c.nA).all fun i => livOK (-1) c.S SCert.D1 K (c.vA i) cks)
    && ((List.range c.nB).all fun i => livOK 0 c.S SCert.D2 K (c.vB i) cks)

end LatticeFracture.Cert

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E genOp shiftOp op one op_one_apply norm_op_one_le evR Good Appr cover
  chain_sound liv_sound exp_add_smul exp_nat_smul exp_apply_zero norm_genOp_le norm_exp_le_of
  norm_exp_sub_one_le norm_exp_sub_one_sub_le exp_pair_le abs_evR_le evR_sub)

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-- The checked properties of a state, for a list of checks and a norm bound. -/
def RChk (cks : List (Fn × ℚ × ℚ)) (K : ℝ) (z : E) : Prop :=
  (∀ c ∈ cks, (c.2.1 : ℝ) ≤ evR c.1 z ∧ evR c.1 z ≤ (c.2.2 : ℝ)) ∧ ‖z‖ ≤ K

theorem phase_soundG (cks : List (Fn × ℚ × ℚ)) (K : ℚ) {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (S a b : ℕ) (hS : 0 < S) (hb : 0 < b)
    (D : ℚ) (h : ℝ) (hh : 0 ≤ h) (hΔD : (a : ℝ) / b + h ≤ (D : ℝ))
    (hD : (D : ℝ) * (437 / 100) ≤ 1 / 4) (v : LState) (y : E) (hg : Good S v y) (n : ℕ)
    (hiv : ∀ i < n + 1, livOK ns S D K (LState.chain ns S a b v i) cks = true)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ (n + 1 : ℕ) * ((a : ℝ) / b) + h) :
    RChk cks K (NormedSpace.exp (t • genOp (2 ^ 256) ns) y) := by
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
  have := liv_sound hns S hS D K _ cks (hiv i (by omega)) hD _ hch s hs0
    (le_trans hs1 hΔD)
  exact this

/-- All checks hold along the whole period (general list of checks). -/
theorem cert_soundG (cks : List (Fn × ℚ × ℚ)) (K : ℚ) (c : RSCert) (hok : c.okG cks K = true) (x : E) (hx0 : x 0 = 1)
    (hx : ‖x - op c.V c.S one‖ ≤ (c.eps0 : ℝ)) (T τ : ℝ)
    (hτ : |τ - c.nA * ((c.a1 : ℝ) / c.b1)| ≤ (c.h : ℝ))
    (hT : T - τ ≤ c.nB * ((c.a2 : ℝ) / c.b2) + (c.h : ℝ)) :
    (∀ t, 0 ≤ t → t ≤ τ → RChk cks K (NormedSpace.exp (t • genOp (2 ^ 256) (-1)) x))
    ∧ (∀ s, 0 ≤ s → s ≤ T - τ → RChk cks K (NormedSpace.exp (s • genOp (2 ^ 256) 0)
        (NormedSpace.exp (τ • genOp (2 ^ 256) (-1)) x))) := by
  unfold RSCert.okG at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hV, hS, hb1, hb2, hh⟩, hhα⟩, hd1⟩, hd2⟩, hnA, hnB⟩, hA⟩, hBc⟩ := hok
  obtain ⟨mA, hmA⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : c.nA ≠ 0)
  obtain ⟨mB, hmB⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : c.nB ≠ 0)
  have hhr : (0 : ℝ) ≤ c.h := by exact_mod_cast hh
  have hhα' : (c.h : ℝ) * (437 / 100) ≤ 1 / 2 := by
    have : ((c.h * Lalpha : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hhα
    unfold Lalpha at this; push_cast at this; exact this
  have hd1' : (c.a1 : ℝ) / c.b1 + (c.h : ℝ) ≤ (Cert.SCert.D1 : ℝ) := by
    have : (((c.a1 : ℚ) / c.b1 + c.h : ℚ) : ℝ) ≤ (Cert.SCert.D1 : ℝ) := by exact_mod_cast hd1
    push_cast at this; exact this
  have hd2' : (c.a2 : ℝ) / c.b2 + (c.h : ℝ) ≤ (Cert.SCert.D2 : ℝ) := by
    have : (((c.a2 : ℚ) / c.b2 + c.h : ℚ) : ℝ) ≤ (Cert.SCert.D2 : ℝ) := by exact_mod_cast hd2
    push_cast at this; exact this
  have hD1 : (Cert.SCert.D1 : ℝ) * (437 / 100) ≤ 1 / 4 := by norm_num [Cert.SCert.D1]
  have hD2 : (Cert.SCert.D2 : ℝ) * (437 / 100) ≤ 1 / 4 := by norm_num [Cert.SCert.D2]
  have hb1r : (0 : ℝ) < c.b1 := by exact_mod_cast hb1
  have hΔ1 : (0 : ℝ) ≤ (c.a1 : ℝ) / c.b1 := by positivity
  have hτ' := abs_le.mp hτ
  have g0 := init_good c hV x hx0 hx
  have nsA : (-1 : ℤ) = -2 ∨ (-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 := Or.inr (Or.inl rfl)
  have nsB : (0 : ℤ) = -2 ∨ (0 : ℤ) = -1 ∨ (0 : ℤ) = 0 := Or.inr (Or.inr rfl)
  refine ⟨?_, ?_⟩
  · intro t ht0 ht
    refine phase_soundG cks K nsA c.S c.a1 c.b1 hS hb1 Cert.SCert.D1 c.h hhr hd1' hD1 c.init x g0 mA
      (fun i hi => hA i (by omega)) t ht0 ?_
    rw [← hmA]; linarith [hτ'.2]
  · -- the state at the switch
    have hr1 : (c.a1 : ℝ) / c.b1 * (437 / 100) ≤ 1 / 4 := by nlinarith
    have g4 := chain_sound nsA c.S c.a1 c.b1 hS hb1 hr1 c.init x g0 c.nA
    set A := genOp (2 ^ 256) (-1) with hAdef
    have hgen : ‖A‖ ≤ 437 / 100 := norm_genOp_le nsA
    set y4 := ((NormedSpace.exp (((c.a1 : ℝ) / c.b1) • A)) ^ c.nA) x with hy4
    set δ := τ - c.nA * ((c.a1 : ℝ) / c.b1) with hδ
    have ez : NormedSpace.exp (τ • A) x = NormedSpace.exp (δ • A) y4 := by
      have e1 := exp_add_smul A δ (c.nA * ((c.a1 : ℝ) / c.b1))
      have e2 := exp_nat_smul A ((c.a1 : ℝ) / c.b1) c.nA
      have e3 : δ + c.nA * ((c.a1 : ℝ) / c.b1) = τ := by rw [hδ]; ring
      rw [e3] at e1
      rw [e1, e2]
      rfl
    have hxn : ‖δ • A‖ ≤ (c.h : ℝ) * (437 / 100) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hτ hgen (norm_nonneg _) hhr
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have n1 := norm_exp_le_of hid (δ • A) hxn (by linarith)
    have n2 := norm_exp_sub_one_le (δ • A) hxn (by linarith)
    obtain ⟨g40, g4N, g4A⟩ := g4
    have hN0 : (0 : ℝ) ≤ (c.vA c.nA).N := le_trans (norm_nonneg _) g4N
    have gS : Good c.S c.vS (NormedSpace.exp (τ • A) x) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hAdef, exp_apply_zero hB nsA]; exact hx0
      · rw [ez]
        show _ ≤ (((1 + 2 * (c.h * Lalpha)) * (c.vA c.nA).N : ℚ) : ℝ)
        unfold Lalpha
        push_cast
        refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
        exact mul_le_mul n1 g4N (norm_nonneg _) (by positivity)
      · rw [ez]
        have hd : ‖NormedSpace.exp (δ • A) y4 - y4‖
            ≤ 2 * ((c.h : ℝ) * (437 / 100)) * ((c.vA c.nA).N : ℝ) := by
          have := ContinuousLinearMap.le_opNorm (NormedSpace.exp (δ • A) - 1) y4
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at this
          refine le_trans this ?_
          exact mul_le_mul n2 g4N (norm_nonneg _) (by positivity)
        have ap := g4A.pert hd
        show Appr _ _ (c.vA c.nA).lo (c.vA c.nA).L
          (((c.vA c.nA).e + 2 * (c.h * Lalpha) * (c.vA c.nA).N : ℚ) : ℝ)
        unfold Lalpha
        push_cast
        exact ap
    intro s hs0 hs
    have hb2r : (0 : ℝ) < c.b2 := by exact_mod_cast hb2
    refine phase_soundG cks K nsB c.S c.a2 c.b2 hS hb2 Cert.SCert.D2 c.h hhr hd2' hD2 c.vS _ gS mB
      (fun i hi => hBc i (by omega)) s hs0 ?_
    rw [← hmB]; linarith


/-! ### Stability of the checks -/

theorem Fn_L_nonneg (f : Fn) : 0 ≤ Fn.L f := by
  unfold Fn.L
  apply List.sum_nonneg
  intro x hx
  obtain ⟨pc, -, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

theorem RChk.stable {cks : List (Fn × ℚ × ℚ)} {μ : ℚ} {K : ℝ} {z₀ z : E}
    (h : RChk (tighten μ cks) K z₀) (hz : ‖z - z₀‖ ≤ (μ : ℝ)) : RChk cks (K + μ) z := by
  obtain ⟨hc, hn⟩ := h
  refine ⟨fun c hcm => ?_, ?_⟩
  · have hm : (c.1, c.2.1 + μ * c.1.L, c.2.2 - μ * c.1.L) ∈ tighten μ cks :=
      List.mem_map.mpr ⟨c, hcm, rfl⟩
    obtain ⟨l1, l2⟩ := hc _ hm
    simp only at l1 l2
    push_cast at l1 l2
    have hL : (0 : ℝ) ≤ (Fn.L c.1 : ℝ) := by exact_mod_cast Fn_L_nonneg c.1
    have e := abs_evR_le c.1 (z - z₀)
    rw [evR_sub] at e
    have e2 : (Fn.L c.1 : ℝ) * ‖z - z₀‖ ≤ (μ : ℝ) * (Fn.L c.1 : ℝ) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz hL
    obtain ⟨e3, e4⟩ := abs_le.mp (le_trans e e2)
    constructor <;> linarith
  · have e : z = z₀ + (z - z₀) := by abel
    rw [e]
    exact le_trans (norm_add_le _ _) (add_le_add hn hz)

/-! ### Bounds for flows -/

theorem norm_exp_pow_le (k : ℕ) : ∀ (X : E →L[ℝ] E) (ρ : ℝ), ‖X‖ ≤ ρ → ρ / 2 ^ k ≤ 1 →
    ‖NormedSpace.exp X‖ ≤ (1 + ρ / 2 ^ k + (ρ / 2 ^ k) ^ 2) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro X ρ hX hρ
    have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h := norm_exp_sub_one_sub_le X hX (by simpa using hρ)
    have e : NormedSpace.exp X = 1 + X + (NormedSpace.exp X - 1 - X) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have := norm_add_le (1 : E →L[ℝ] E) X
    simp only [pow_zero, div_one, pow_one]
    linarith
  | succ k ih =>
    intro X ρ hX hρ
    have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hX
    have hh : ‖(1 / 2 : ℝ) • X‖ ≤ ρ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have h2 : ρ / 2 / 2 ^ k ≤ 1 := by
      have : ρ / 2 / 2 ^ k = ρ / 2 ^ (k + 1) := by rw [pow_succ]; field_simp
      rw [this]; exact hρ
    have i := ih ((1 / 2 : ℝ) • X) (ρ / 2) hh h2
    have e := exp_add_smul X (1 / 2 : ℝ) (1 / 2)
    have e1 : ((1 / 2 : ℝ) + 1 / 2) • X = X := by norm_num
    rw [e1] at e
    rw [e]
    refine le_trans (norm_mul_le _ _) ?_
    have e2 : ρ / 2 / 2 ^ k = ρ / 2 ^ (k + 1) := by rw [pow_succ]; field_simp
    rw [e2] at i
    have n0 := norm_nonneg (NormedSpace.exp ((1 / 2 : ℝ) • X))
    calc ‖NormedSpace.exp ((1 / 2 : ℝ) • X)‖ * ‖NormedSpace.exp ((1 / 2 : ℝ) • X)‖
        ≤ (1 + ρ / 2 ^ (k + 1) + (ρ / 2 ^ (k + 1)) ^ 2) ^ 2 ^ k
          * (1 + ρ / 2 ^ (k + 1) + (ρ / 2 ^ (k + 1)) ^ 2) ^ 2 ^ k :=
          mul_le_mul i i n0 (le_trans n0 i)
      _ = _ := by rw [← pow_add]; congr 1; rw [pow_succ]; ring

theorem flow_split (G : E →L[ℝ] E) (s t : ℝ) (y : E) :
    NormedSpace.exp ((s + t) • G) y = NormedSpace.exp (s • G) (NormedSpace.exp (t • G) y) := by
  have h := exp_add_smul G s t
  rw [h]; rfl

/-- Flow of a generator over a time `t ≤ tm`, with a bound from `64` substeps. -/
theorem norm_flow_le {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (t tm : ℝ) (ht : |t| ≤ tm)
    (h1 : tm * (437 / 100) / 2 ^ 6 ≤ 1) :
    ‖NormedSpace.exp (t • genOp (2 ^ 256) ns)‖
      ≤ (1 + tm * (437 / 100) / 2 ^ 6 + (tm * (437 / 100) / 2 ^ 6) ^ 2) ^ 2 ^ 6 := by
  have hg := norm_genOp_le hns
  have htm : 0 ≤ tm := le_trans (abs_nonneg _) ht
  refine norm_exp_pow_le 6 _ _ ?_ h1
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ht hg (norm_nonneg _) htm

/-- **Bound for the flow of phase A at all times up to `τr`**, from the bound `N` at `τr`:
directly for `t ≤ θ`, backwards from `τr` for `t ≥ θ`. -/
theorem sup_flow_le (τr θ N ν : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ τr)
    (hN : ‖NormedSpace.exp (τr • genOp (2 ^ 256) (-1))‖ ≤ N)
    (h1 : θ * (437 / 100) / 2 ^ 6 ≤ 1) (h2 : (τr - θ) * (437 / 100) / 2 ^ 6 ≤ 1)
    (b1 : (1 + θ * (437 / 100) / 2 ^ 6 + (θ * (437 / 100) / 2 ^ 6) ^ 2) ^ 2 ^ 6 ≤ ν)
    (b2 : (1 + (τr - θ) * (437 / 100) / 2 ^ 6 + ((τr - θ) * (437 / 100) / 2 ^ 6) ^ 2) ^ 2 ^ 6 * N
      ≤ ν) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ τr) :
    ‖NormedSpace.exp (t • genOp (2 ^ 256) (-1))‖ ≤ ν := by
  have nsA : (-1 : ℤ) = -2 ∨ (-1 : ℤ) = -1 ∨ (-1 : ℤ) = 0 := Or.inr (Or.inl rfl)
  by_cases hc : t ≤ θ
  · exact le_trans (norm_flow_le nsA t θ (by rw [abs_of_nonneg ht0]; exact hc) h1) b1
  · push_neg at hc
    have hb := norm_flow_le nsA (t - τr) (τr - θ)
      (by rw [abs_of_nonpos (sub_nonpos.mpr ht)]; linarith only [hc]) h2
    revert hb hN
    generalize genOp (2 ^ 256) (-1) = A
    intro hN hb
    have e := exp_add_smul A (t - τr) τr
    have e1 : t - τr + τr = t := by ring
    rw [e1] at e
    rw [e]
    refine le_trans (norm_mul_le _ _) (le_trans ?_ b2)
    exact mul_le_mul hb hN (norm_nonneg _) (le_trans (norm_nonneg _) hb)

/-- The two flows from the same state over a short time differ only through the strain of the
switching bond minus the threshold, and at second order. -/
theorem pair_vec (σ qm : ℝ) (h0 : 0 ≤ σ) (hσ : σ ≤ qm) (hqα : qm * (437 / 100) ≤ 1 / 2)
    (w : E) (hw0 : w 0 = 1) (Z s : ℝ) (hZ : ‖w‖ ≤ Z) (hs : |ℓs w - 1| ≤ s) :
    ‖NormedSpace.exp (σ • genOp (2 ^ 256) (-1)) w - NormedSpace.exp (σ • genOp (2 ^ 256) 0) w‖
      ≤ (1 + 2 * (qm * (437 / 100))) * (5 * (qm * (437 / 100)) ^ 2 * Z + qm * (3 / 4) * s) := by
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hqm : 0 ≤ qm := le_trans h0 hσ
  have hσa : |σ| ≤ qm := by rw [abs_of_nonneg h0]; exact hσ
  set P := NormedSpace.exp ((-σ) • Bo) * NormedSpace.exp (σ • A) with hP
  have hpair := exp_pair_le one_le A Bo σ (437 / 100) (qm * (437 / 100)) nA nB
    (mul_le_mul_of_nonneg_right hσa (by norm_num)) hqα
  have hPw : ‖(P - 1) w‖ ≤ 5 * (qm * (437 / 100)) ^ 2 * Z + qm * (3 / 4) * s := by
    have e : (P - 1) w = (P - 1 - σ • (A - Bo)) w + σ • ((A - Bo) w) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul hpair hZ (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      have g := gen_diff_norm w
      rw [hw0] at g
      calc |σ| * ‖(A - Bo) w‖ ≤ qm * (3 / 4 * |ℓs w - 1|) :=
            mul_le_mul hσa g (norm_nonneg _) hqm
        _ ≤ qm * (3 / 4 * s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) hqm
        _ = _ := by ring
  have hx : ‖σ • Bo‖ ≤ qm * (437 / 100) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hσa nB (norm_nonneg _) hqm
  have hEB := norm_exp_le_of one_le (σ • Bo) hx (by linarith)
  have e1 : NormedSpace.exp (σ • Bo) * NormedSpace.exp ((-σ) • Bo) = 1 := by
    have h := exp_add_smul Bo σ (-σ)
    rw [add_neg_cancel, zero_smul, NormedSpace.exp_zero] at h
    exact h.symm
  have e : NormedSpace.exp (σ • A) w - NormedSpace.exp (σ • Bo) w
      = NormedSpace.exp (σ • Bo) ((P - 1) w) := by
    have : NormedSpace.exp (σ • Bo) ((P - 1) w)
        = (NormedSpace.exp (σ • Bo) * NormedSpace.exp ((-σ) • Bo)) (NormedSpace.exp (σ • A) w)
          - NormedSpace.exp (σ • Bo) w := by
      simp only [hP, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.one_apply, map_sub]
    rw [this, e1]; rfl
  rw [e]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  exact mul_le_mul hEB hPw (norm_nonneg _) (by positivity)

theorem window_arith (c1 Pc a ν2 : ℝ) (hc : 1 ≤ c1) (hP : 0 ≤ Pc) (ha : 0 ≤ a) (hν : 1 ≤ ν2) :
    a ≤ c1 * (Pc + a) ∧ c1 * Pc + a ≤ c1 * (Pc + a) ∧ c1 * (Pc + a) ≤ ν2 * (c1 * (Pc + a)) := by
  have h1 : 0 ≤ c1 * (Pc + a) := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **The sign window near a reference trajectory.**  If the tightened checks hold along the
two flows from a reference vector `v` with switch time `τr`, and the periodic orbit at `(T, τ)`
starts within `d` of `v` with `|τ - τr| ≤ qm`, then the window of sign conditions holds along
the periodic orbit. -/
theorem window_near (T τ τr bmax qm d Vn ν1 ν2 sref : ℝ) (μ : ℚ) (v : E) (hv0 : v 0 = 1)
    (hVn : ‖v‖ ≤ Vn) (hQ : Contr T τ) (hd : ‖xstar T τ - v‖ ≤ d)
    (hτ0 : 0 ≤ τ) (hτr0 : 0 ≤ τr) (hq : |τ - τr| ≤ qm) (hqα : qm * (437 / 100) ≤ 1 / 2)
    (hb : T - τr ≤ bmax) (hqb : qm ≤ bmax)
    (hν1 : ∀ t, 0 ≤ t → t ≤ τr → ‖NormedSpace.exp (t • genOp (2 ^ 256) (-1))‖ ≤ ν1)
    (hν2 : ∀ s, 0 ≤ s → s ≤ T - τ → ‖NormedSpace.exp (s • genOp (2 ^ 256) 0)‖ ≤ ν2)
    (hν21 : 1 ≤ ν2)
    (hsref : |ℓs (NormedSpace.exp (τr • genOp (2 ^ 256) (-1)) v) - 1| ≤ sref)
    (refA : ∀ t, 0 ≤ t → t ≤ τr →
      RChk (tighten μ rchecks) 249 (NormedSpace.exp (t • genOp (2 ^ 256) (-1)) v))
    (refB : ∀ s, 0 ≤ s → s ≤ bmax → RChk (tighten μ rchecks) 249
      (NormedSpace.exp (s • genOp (2 ^ 256) 0) (NormedSpace.exp (τr • genOp (2 ^ 256) (-1)) v)))
    (hμ : ν2 * ((1 + 2 * (qm * (437 / 100)))
        * (5 * (qm * (437 / 100)) ^ 2 * (ν1 * (Vn + d))
          + qm * (3 / 4) * (sref + 8 / 3 * (ν1 * d)
            + 16 / 3 * (qm * (437 / 100)) * (ν1 * (Vn + d)))
          + ν1 * d)) ≤ (μ : ℝ))
    (hμ1 : (μ : ℝ) ≤ 1) : Window T τ := by
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set x := xstar T τ with hx
  have hx0 : x 0 = 1 := xstar_zero hQ
  have hd0 : 0 ≤ d := le_trans (norm_nonneg _) hd
  have hqm : 0 ≤ qm := le_trans (abs_nonneg _) hq
  have hVn0 : 0 ≤ Vn := le_trans (norm_nonneg _) hVn
  have hν10 : 0 ≤ ν1 := le_trans (norm_nonneg _) (hν1 0 le_rfl hτr0)
  have hsref0 : 0 ≤ sref := le_trans (abs_nonneg _) hsref
  have hxn : ‖x‖ ≤ Vn + d := by
    have e : x = v + (x - v) := by abel
    rw [e]; exact le_trans (norm_add_le _ _) (add_le_add hVn hd)
  set Z := ν1 * (Vn + d) with hZ
  set s1 := sref + 8 / 3 * (ν1 * d) with hs1
  set s2 := s1 + 16 / 3 * (qm * (437 / 100)) * Z with hs2
  set c1 := 1 + 2 * (qm * (437 / 100)) with hc1
  set Pc := 5 * (qm * (437 / 100)) ^ 2 * Z + qm * (3 / 4) * s2 with hPc
  set M0 := c1 * (Pc + ν1 * d) with hM0
  have hZ0 : 0 ≤ Z := mul_nonneg hν10 (by linarith)
  have hs10 : 0 ≤ s1 := by have := mul_nonneg hν10 hd0; rw [hs1]; linarith
  have hs20 : 0 ≤ s2 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3) (by positivity : 0 ≤ qm * (437 / 100))) hZ0
    rw [hs2]; linarith
  have hPc0 : 0 ≤ Pc := by rw [hPc]; positivity
  have hc11 : 1 ≤ c1 := by
    have := mul_nonneg hqm (by norm_num : (0 : ℝ) ≤ 437 / 100)
    rw [hc1]; linarith
  have hνd : 0 ≤ ν1 * d := mul_nonneg hν10 hd0
  obtain ⟨ia, ib, ic⟩ := window_arith c1 Pc (ν1 * d) ν2 hc11 hPc0 hνd hν21
  have hM00 : 0 ≤ M0 := le_trans hνd ia
  have hmv : ν2 * M0 ≤ (μ : ℝ) := hμ
  have key : ∀ y y₀ : E, RChk (tighten μ rchecks) 249 y₀ → ‖y - y₀‖ ≤ ν2 * M0 → Win y := by
    intro y y₀ h hy
    have h2 := h.stable (le_trans hy hmv)
    have h3 : RPchk y := ⟨h2.1, le_trans h2.2 (by linarith)⟩
    exact h3.win
  -- reference and actual states at the reference switch time
  have dA : ∀ t, 0 ≤ t → t ≤ τr →
      ‖NormedSpace.exp (t • A) x - NormedSpace.exp (t • A) v‖ ≤ ν1 * d := by
    intro t h0 h1
    rw [← map_sub]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul (hν1 t h0 h1) hd (norm_nonneg _) hν10)
  have nA' : ∀ t, 0 ≤ t → t ≤ τr → ‖NormedSpace.exp (t • A) x‖ ≤ Z := by
    intro t h0 h1
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul (hν1 t h0 h1) hxn (norm_nonneg _) hν10)
  have z0 : ∀ t : ℝ, NormedSpace.exp (t • A) x 0 = 1 := by
    intro t; rw [hA, exp_apply_zero hB (Or.inr (Or.inl rfl)), hx0]
  set zx := NormedSpace.exp (τr • A) x with hzx
  set zv := NormedSpace.exp (τr • A) v with hzv
  have hzd : ‖zx - zv‖ ≤ ν1 * d := dA τr hτr0 le_rfl
  have hzs : |ℓs zx - 1| ≤ s1 := by
    have t1 := abs_ℓs_sub_le zx zv
    have e : ℓs zx - 1 = (ℓs zx - ℓs zv) + (ℓs zv - 1) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [hs1]; linarith
  have pairP : ∀ σ, 0 ≤ σ → σ ≤ qm → ∀ w : E, w 0 = 1 → ‖w‖ ≤ Z → |ℓs w - 1| ≤ s2 →
      ‖NormedSpace.exp (σ • A) w - NormedSpace.exp (σ • Bo) w‖ ≤ c1 * Pc :=
    fun σ h0 h1 w hw0 hwZ hws => pair_vec σ qm h0 h1 hqα w hw0 Z s2 hwZ hws
  have EBn : ∀ σ, 0 ≤ σ → σ ≤ qm → ‖NormedSpace.exp (σ • Bo)‖ ≤ c1 := by
    intro σ h0 h1
    have hxx : ‖σ • Bo‖ ≤ qm * (437 / 100) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul h1 nB (norm_nonneg _) hqm
    exact norm_exp_le_of one_le (σ • Bo) hxx (by linarith)
  have hs12 : s1 ≤ s2 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3) (by positivity : 0 ≤ qm * (437 / 100))) hZ0
    rw [hs2]; linarith
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  rcases le_total τr τ with hcase | hcase
  · -- the switch is later than the reference switch
    have core : ∀ σ, 0 ≤ σ → σ ≤ τ - τr →
        ‖NormedSpace.exp (σ • A) zx - NormedSpace.exp (σ • Bo) zv‖ ≤ M0 := by
      intro σ h0 h1
      have e : NormedSpace.exp (σ • A) zx - NormedSpace.exp (σ • Bo) zv
          = (NormedSpace.exp (σ • A) zx - NormedSpace.exp (σ • Bo) zx)
            + NormedSpace.exp (σ • Bo) (zx - zv) := by rw [map_sub]; abel
      rw [e]
      refine le_trans (norm_add_le _ _) ?_
      have t1 := pairP σ h0 (by linarith) zx (z0 τr) (nA' τr hτr0 le_rfl) (le_trans hzs hs12)
      have t2 := le_trans (ContinuousLinearMap.le_opNorm (NormedSpace.exp (σ • Bo)) (zx - zv))
        (mul_le_mul (EBn σ h0 (by linarith)) hzd (norm_nonneg _) (by linarith))
      rw [hM0]; linarith
    refine ⟨fun t ht0 ht => ?_, fun t ht0 ht => ?_⟩
    · show Win (NormedSpace.exp (t • A) x)
      by_cases hc : t ≤ τr
      · exact key _ _ (refA t ht0 hc) (le_trans (dA t ht0 hc) (le_trans ia ic))
      · push_neg at hc
        have e : NormedSpace.exp (t • A) x = NormedSpace.exp ((t - τr) • A) zx := by
          rw [hzx, ← flow_split]; congr 2; ring
        rw [e]
        exact key _ _ (refB (t - τr) (by linarith) (by linarith))
          (le_trans (core (t - τr) (by linarith) (by linarith)) ic)
    · show Win (NormedSpace.exp ((t - τ) • Bo) (NormedSpace.exp (τ • A) x))
      have e1 : NormedSpace.exp (τ • A) x = NormedSpace.exp ((τ - τr) • A) zx := by
        rw [hzx, ← flow_split]; congr 2; ring
      have e2 : NormedSpace.exp ((t - τ + (τ - τr)) • Bo) zv
          = NormedSpace.exp ((t - τ) • Bo) (NormedSpace.exp ((τ - τr) • Bo) zv) := flow_split _ _ _ _
      have r := refB (t - τ + (τ - τr)) (by linarith) (by linarith)
      rw [e2] at r
      rw [e1]
      refine key _ _ r ?_
      rw [← map_sub]
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul (hν2 (t - τ) (by linarith) (by linarith))
        (core (τ - τr) (by linarith) le_rfl) (norm_nonneg _) (by linarith)
  · -- the switch is earlier than the reference switch
    set zx' := NormedSpace.exp (τ • A) x with hzx'
    have hzx'n : ‖zx'‖ ≤ Z := nA' τ hτ0 hcase
    have ezx : zx = NormedSpace.exp ((τr - τ) • A) zx' := by
      rw [hzx, hzx', ← flow_split]; congr 2; ring
    have hdz : ‖zx - zx'‖ ≤ 2 * (qm * (437 / 100)) * Z := by
      have e : zx - zx' = (NormedSpace.exp ((τr - τ) • A) - 1) zx' := by
        rw [ezx]; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      rw [e]
      have hxx : ‖(τr - τ) • A‖ ≤ qm * (437 / 100) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul (by linarith) nA (norm_nonneg _) hqm
      have := norm_exp_sub_one_le ((τr - τ) • A) hxx (by linarith)
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul this hzx'n (norm_nonneg _) (by positivity))
    have hzs' : |ℓs zx' - 1| ≤ s2 := by
      have t1 := abs_ℓs_sub_le zx' zx
      rw [norm_sub_rev] at t1
      have e : ℓs zx' - 1 = (ℓs zx' - ℓs zx) + (ℓs zx - 1) := by ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [hs2]; linarith
    have core : ∀ σ, 0 ≤ σ → σ ≤ τr - τ →
        ‖NormedSpace.exp (σ • Bo) zx' - NormedSpace.exp ((σ + τ) • A) v‖ ≤ c1 * Pc + ν1 * d := by
      intro σ h0 h1
      have e : NormedSpace.exp (σ • Bo) zx' - NormedSpace.exp ((σ + τ) • A) v
          = -(NormedSpace.exp (σ • A) zx' - NormedSpace.exp (σ • Bo) zx')
            + (NormedSpace.exp ((σ + τ) • A) x - NormedSpace.exp ((σ + τ) • A) v) := by
        rw [hzx', flow_split A σ τ x]; abel
      rw [e]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_neg]
      have t1 := pairP σ h0 (by linarith) zx' (z0 τ) hzx'n hzs'
      have t2 := dA (σ + τ) (by linarith) (by linarith)
      linarith
    refine ⟨fun t ht0 ht => ?_, fun t ht0 ht => ?_⟩
    · show Win (NormedSpace.exp (t • A) x)
      exact key _ _ (refA t ht0 (by linarith)) (le_trans (dA t ht0 (by linarith)) (le_trans ia ic))
    · show Win (NormedSpace.exp ((t - τ) • Bo) zx')
      by_cases hc : t ≤ τr
      · have r := refA (t - τ + τ) (by linarith) (by linarith)
        exact key _ _ r (le_trans (core (t - τ) (by linarith) (by linarith)) (le_trans ib ic))
      · push_neg at hc
        have e1 : NormedSpace.exp ((t - τ) • Bo) zx'
            = NormedSpace.exp ((t - τr) • Bo) (NormedSpace.exp ((τr - τ) • Bo) zx') := by
          rw [← flow_split]; congr 2; ring
        have e2 : zv = NormedSpace.exp ((τr - τ + τ) • A) v := by
          rw [hzv]; congr 2; ring
        rw [e1]
        refine key _ _ (refB (t - τr) (by linarith) (by linarith)) ?_
        rw [← map_sub, e2]
        refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
        have hn := hν2 (t - τr) (by linarith) (by linarith)
        exact le_trans (mul_le_mul hn (core (τr - τ) (by linarith) le_rfl) (norm_nonneg _)
          (by linarith)) (mul_le_mul_of_nonneg_left ib (by linarith))

end LatticeFracture.Range
