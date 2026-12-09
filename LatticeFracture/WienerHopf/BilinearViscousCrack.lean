/-
# The steady crack of the bilinear lattice with bonds beyond `d_on` (bond viscosity)

For a softening bilinear bond law with large-strain stiffness `k₁ = k`, small-strain stiffness
`k₀ = k + κ`, crack speed below the large-strain sound speed (`m w² < k`), positive bond
viscosity and a load large enough that the wake of the `k₁` chain is stretched beyond `d_on`
(`(k - m w²) d_on² < k_p r²`), the steady crack exists for every sufficiently small stiffness
jump `κ`.  Its wake is flat with strain above `d_on`: bonds behind the tip zone are on the
large-strain branch, bonds ahead on the small-strain branch.
-/
import LatticeFracture.WienerHopf.BilinearSolver

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem small_of_le {κ X Y : ℝ} (hκ : 0 ≤ κ) (h : κ ≤ Y / (|X| + 1)) : κ * X ≤ Y := by
  have hX : 0 < |X| + 1 := by positivity
  have h1 := (le_div_iff₀ hX).mp h
  have h2 : κ * X ≤ κ * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) hκ
  nlinarith

set_option maxHeartbeats 3200000 in
/-- **Existence of the steady crack with bonds beyond `d_on`** (bilinear lattice, bond
viscosity, small stiffness jump). -/
theorem bilinear_viscous_crack_exists {k m kp w ν r don : ℝ} (hb : 0 < m * w ^ 2)
    (hbk : m * w ^ 2 < k) (hkp : 0 < kp) (hkpb : kp < 36 * (m * w ^ 2)) (hν : 0 < ν * w)
    (hr : 0 < r) (hdon : 0 < don) (hbig : (k - m * w ^ 2) * don ^ 2 < kp * r ^ 2) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∃ (ε c₀ C δ L : ℝ) (U U1 U2 : ℝ → ℝ),
        SteadyViscousCrack (biharmonic (k + κ) k don hdon.le) m kp w ν U U1 U2 ∧ 0 < δ ∧
        U 0 = -r ∧
        (∀ η, |U η| ≤ C * Real.exp (-δ * η) ∧ |U1 η| ≤ C * Real.exp (-δ * η)) ∧
        (∀ η, η ≤ 0 → |U η - (ε * η + c₀)| ≤ C * Real.exp (δ * η) ∧
          |U1 η - ε| ≤ C * Real.exp (δ * η)) ∧
        don < ε ∧ (∀ x, x ≤ -L → don ≤ U (x + 1) - U x) ∧
        (∀ x, L - 1 ≤ x → U (x + 1) - U x ≤ don) ∧
        kp / 2 * r ^ 2 ≤ (biharmonic (k + κ) k don hdon.le).force ε * ε
          - (biharmonic (k + κ) k don hdon.le).energy ε - m * w ^ 2 / 2 * ε ^ 2 := by
  have hk : 0 < k := by linarith
  have vd : ViscData k (m * w ^ 2) kp (ν * w) := ⟨hk, hb, hbk, hkp, hkpb, hν⟩
  obtain ⟨σ, B, Lp, Lm, W, him, hlim⟩ := vd.exists_ViscWH_real
  obtain ⟨q0, κ₀, A, hq0, hκ₀, hA, hAκ₀, hmix⟩ := W.exists_mix
  have hσ := W.hσ
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = σ / 2 := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℝ, Bt = B + 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  obtain ⟨LP, LM, hmix'⟩ : ∃ LP LM : ℝ → ℂ → ℂ, ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      MixWH k (m * w ^ 2) kp (ν * w) κ s Bt q0 (LP κ) (LM κ) ∧
      (∀ ξ : ℂ, -s < ξ.im → ‖LP κ ξ - Lp ξ‖ ≤ A * κ) ∧
      (∀ ξ : ℂ, ξ.im < s → ‖LM κ ξ - Lm ξ‖ ≤ A * κ) :=
    ⟨fun κ ξ => Lp ξ + splitP (ellMix k (m * w ^ 2) kp (ν * w) κ) ξ,
      fun κ ξ => Lm ξ + splitM (ellMix k (m * w ^ 2) kp (ν * w) κ) ξ, fun κ h0 h1 => by
        obtain ⟨M, p, n⟩ := hmix κ h0 h1
        rw [hs, hBt]
        refine ⟨M, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
        · rw [add_sub_cancel_left]; exact p ξ hξ
        · rw [add_sub_cancel_left]; exact n ξ hξ⟩
  -- the reference chain `κ = 0`
  obtain ⟨M0, p0, n0⟩ := hmix' 0 le_rfl hκ₀.le
  have eq0 : ∀ ξ : ℂ, -s < ξ.im → LP 0 ξ = Lp ξ := fun ξ h =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using p0 ξ h))
  have eqm0 : ∀ ξ : ℂ, ξ.im < s → LM 0 ξ = Lm ξ := fun ξ h =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using n0 ξ h))
  have him0 : (LP 0 0).im = 0 := by
    rw [eq0 0 (by simpa using hs0)]; exact him
  have hlim0 : Tendsto (fun t : ℝ => LP 0 ((t : ℂ) * I)) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eq0 _ (by simp; linarith)).symm
  have h00 : Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) 0 = 1 := M0.hom_tip hlim0
  obtain ⟨εh, hεh, hN0⟩ := M0.homN_zero_neg hbk him0
  have hh0 : 1 / 2 ≤ ‖Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) 0‖ := by
    rw [h00]; norm_num
  have Sv0 := M0.solver (by norm_num : (0 : ℝ) ≤ 1) (L := 0) le_rfl hh0
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = hPhi kp s q0 Bt + hWk kp s q0 Bt := ⟨_, rfl⟩
  have hD00 : 0 ≤ D0 := by rw [hD0]; exact Sv0.hDH
  obtain ⟨cH0, hcH0⟩ : ∃ cH0 : ℂ, cH0 = deriv (homN (LM 0)) 0 * I := ⟨_, rfl⟩
  have ref := Sv0.ref_wake (r := r) hb.ne' hν.le
  simp only [h00, div_one, hN0, Complex.neg_re, Complex.ofReal_re] at ref
  have hεref : don < r * εh := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 0 < r * εh := mul_pos hr hεh
    have h2 : (r * εh) ^ 2 ≤ don ^ 2 := by nlinarith
    have h3 : 0 < k - m * w ^ 2 := by linarith
    have h4 : (r * -εh) ^ 2 = (r * εh) ^ 2 := by ring
    rw [h4] at ref
    nlinarith
  have rw0 : ∀ η : ℝ, η ≤ 0 →
      ‖Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) η - (-(εh : ℂ) * η + cH0)‖
        ≤ D0 * Real.exp (s / 4 * η) := by
    intro η hη
    have := (Sv0.H_wake η hη).1
    simp only [h00, div_one, hN0] at this
    rw [hD0, hcH0]
    exact this
  have dec0 : ∀ η : ℝ, ‖Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) η‖
      ≤ D0 * Real.exp (-(s / 4) * η) := by
    intro η
    have := (Sv0.H_dec η).1
    simp only [h00, div_one] at this
    rw [hD0]
    exact this
  -- margin and window
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min (r * εh - don) don / 4 := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμdef]
    have : 0 < min (r * εh - don) don := lt_min (by linarith) hdon
    linarith
  have hμ1 : 4 * μ ≤ r * εh - don := by
    rw [hμdef]; linarith [min_le_left (r * εh - don) don]
  have hμ2 : 4 * μ ≤ don := by
    rw [hμdef]; linarith [min_le_right (r * εh - don) don]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * r * D0 / μ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htμ : μ * t = 2 * r * D0 := by rw [ht]; field_simp
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 1 + t / (s / 4) := ⟨_, rfl⟩
  have hL : 1 ≤ L := by
    rw [hLdef]
    have : 0 ≤ t / (s / 4) := by positivity
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLt : s / 4 * (L - 1) = t := by rw [hLdef]; field_simp; ring
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = Real.exp (-t) := ⟨_, rfl⟩
  have hEtpos : 0 < Et := by rw [hEt]; exact Real.exp_pos _
  have hEt1 : Et * (t + 1) ≤ 1 := by
    have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    calc Et * (t + 1) ≤ Et * Real.exp t := mul_le_mul_of_nonneg_left h2 hEtpos.le
      _ = 1 := by rw [hEt, ← Real.exp_add]; simp
  have hsmall : r * (2 * D0 * Et) ≤ μ := by
    have h1 : μ * (Et * (t + 1)) ≤ μ * 1 := mul_le_mul_of_nonneg_left hEt1 hμ.le
    have h2 : μ * t * Et = 2 * r * D0 * Et := by rw [htμ]
    have h3 := mul_pos hμ hEtpos
    nlinarith
  have refb : ∀ x : ℝ, x ≤ -L → r * εh - μ
      ≤ -r * (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
        - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x).re := by
    intro x hx
    have w1 := rw0 (x + 1) (by linarith)
    have w2 := rw0 x (by linarith)
    have hE0 : Real.exp (s / 4 * x) ≤ Real.exp (s / 4 * (x + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hE1 : Real.exp (s / 4 * (x + 1)) ≤ Et := by
      rw [hEt]
      refine Real.exp_le_exp.mpr ?_
      have : s / 4 * (x + 1) ≤ s / 4 * (-(L - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have e : (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
          - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x) - (-(εh : ℂ))
        = (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
            - (-(εh : ℂ) * ((x + 1 : ℝ) : ℂ) + cH0))
          - (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x - (-(εh : ℂ) * x + cH0)) := by
      push_cast; ring
    have hn : ‖(Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
          - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x) - (-(εh : ℂ))‖ ≤ 2 * D0 * Et := by
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have a1 := w1.trans (mul_le_mul_of_nonneg_left hE1 hD00)
      have a2 := w2.trans (mul_le_mul_of_nonneg_left (hE0.trans hE1) hD00)
      linarith
    have hre := (Complex.abs_re_le_norm _).trans hn
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
    obtain ⟨-, q⟩ := abs_le.mp hre
    have := mul_le_mul_of_nonneg_left q hr.le
    nlinarith
  have refa : ∀ x : ℝ, L - 1 ≤ x →
      -r * (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
        - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x).re ≤ μ := by
    intro x hx
    have d1 := dec0 (x + 1)
    have d2 := dec0 x
    have hE2 : Real.exp (-(s / 4) * x) ≤ Et := by
      rw [hEt]
      refine Real.exp_le_exp.mpr ?_
      have : s / 4 * (L - 1) ≤ s / 4 * x := mul_le_mul_of_nonneg_left hx (by linarith)
      linarith
    have hE1 : Real.exp (-(s / 4) * (x + 1)) ≤ Real.exp (-(s / 4) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hn : ‖Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
          - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x‖ ≤ 2 * D0 * Et := by
      refine (norm_sub_le _ _).trans ?_
      have a1 := d1.trans (mul_le_mul_of_nonneg_left (hE1.trans hE2) hD00)
      have a2 := d2.trans (mul_le_mul_of_nonneg_left hE2 hD00)
      linarith
    have hre := (Complex.abs_re_le_norm _).trans hn
    obtain ⟨p, -⟩ := abs_le.mp hre
    have := mul_le_mul_of_nonneg_left p hr.le
    nlinarith
  -- constants of the solver on the window, independent of `κ`
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = hPhi kp s q0 Bt * Real.exp (s / 4 * (L + 1)) := ⟨_, rfl⟩
  obtain ⟨SH, hSH⟩ : ∃ SH : ℝ,
      SH = 2 * (Real.exp Bt + hWk kp s q0 Bt + 2 * hPhi kp s q0 Bt) := ⟨_, rfl⟩
  obtain ⟨CY, hCY⟩ : ∃ CY : ℝ, CY = yD k (m * w ^ 2) kp (ν * w) s Bt q0 * Real.exp L
      * Real.exp (s / 4 * (L + 1)) := ⟨_, rfl⟩
  obtain ⟨SY, hSY⟩ : ∃ SY : ℝ, SY = yS k (m * w ^ 2) kp (ν * w) s Bt q0 * Real.exp L :=
    ⟨_, rfl⟩
  obtain ⟨ΦD, hΦD⟩ : ∃ ΦD : ℝ,
      ΦD = phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt) := ⟨_, rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = devC kp s q0 Bt A := ⟨_, rfl⟩
  obtain ⟨κs, hκs⟩ : ∃ κs : ℝ, κs = min (min κ₀ 1)
      (min (min (1 / (|ΦD| + 1)) (μ / (|r * Dv| + 1)))
        (min (1 / 2 / (|8 * CY * (CH + 1)| + 1))
          (μ / 2 / (|(CY * SH + SY) * (16 * r * CH)| + 1)))) := ⟨_, rfl⟩
  have hκs0 : 0 < κs := by
    rw [hκs]
    refine lt_min (lt_min hκ₀ one_pos) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> positivity
  refine ⟨κs, hκs0, fun κ hκ hκle => ?_⟩
  have c0 : κ ≤ κ₀ := hκle.trans (by
    rw [hκs]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hκ1 : κ ≤ 1 := hκle.trans (by
    rw [hκs]; exact (min_le_left _ _).trans (min_le_right _ _))
  have c2 : κ * ΦD ≤ 1 := small_of_le hκ (hκle.trans (by
    rw [hκs]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have c3 : κ * (r * Dv) ≤ μ := small_of_le hκ (hκle.trans (by
    rw [hκs]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have c4 : κ * (8 * CY * (CH + 1)) ≤ 1 / 2 := small_of_le hκ (hκle.trans (by
    rw [hκs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have c5 : κ * ((CY * SH + SY) * (16 * r * CH)) ≤ μ / 2 := small_of_le hκ (hκle.trans (by
    rw [hκs]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨M, hP, hN⟩ := hmix' κ hκ c0
  have hAκ : A * κ ≤ 1 := (mul_le_mul_of_nonneg_left c0 hA).trans hAκ₀
  have hP' : ∀ ξ : ℂ, -s < ξ.im → ‖LP κ ξ - LP 0 ξ‖ ≤ A * κ := fun ξ h => by
    rw [eq0 ξ h]; exact hP ξ h
  have hN' : ∀ ξ : ℂ, ξ.im < s → ‖LM κ ξ - LM 0 ξ‖ ≤ A * κ := fun ξ h => by
    rw [eqm0 ξ h]; exact hN ξ h
  rw [hΦD] at c2
  obtain ⟨hhalf, hdev⟩ := hom_dev M M0 hA hAκ hP' hN' h00 c2
  rw [← hDv] at hdev
  have Sv := M.solver hκ1 hL0 hhalf
  rw [← hCH, ← hSH, ← hCY, ← hSY] at Sv
  have hstr : ∀ x : ℝ,
      |(Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) (x + 1) / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0
          - Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) x
            / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0).re
        - (Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) (x + 1)
          - Hc k (m * w ^ 2) kp (ν * w) 0 s (LP 0) x).re| ≤ κ * Dv := by
    intro x
    rw [← Complex.sub_re, ← sub_div]
    exact (Complex.abs_re_le_norm _).trans (hdev x)
  have hrd : r * (κ * Dv) ≤ μ := by
    have : r * (κ * Dv) = κ * (r * Dv) := by ring
    rw [this]; exact c3
  have hm1 : ∀ x : ℝ, x ≤ -L → don + μ
      ≤ -r * ((fun x => Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) x
            / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0) (x + 1)
          - (fun x => Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) x
            / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0) x).re := by
    intro x hx
    beta_reduce
    obtain ⟨p, q⟩ := abs_le.mp (hstr x)
    have h1 := refb x hx
    have h2 := mul_le_mul_of_nonneg_left q hr.le
    nlinarith
  have hm2 : ∀ x : ℝ, L - 1 ≤ x →
      -r * ((fun x => Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) x
            / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0) (x + 1)
          - (fun x => Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) x
            / Hc k (m * w ^ 2) kp (ν * w) κ s (LP κ) 0) x).re ≤ don - μ := by
    intro x hx
    beta_reduce
    obtain ⟨p, q⟩ := abs_le.mp (hstr x)
    have h1 := refa x hx
    have h2 := mul_le_mul_of_nonneg_left p hr.le
    nlinarith
  have hs1 : 8 * κ * CY * (CH + 1) ≤ 1 / 2 := by
    have : 8 * κ * CY * (CH + 1) = κ * (8 * CY * (CH + 1)) := by ring
    rw [this]; exact c4
  have hs2 : (CY * SH + SY) * (16 * κ * r * CH) ≤ μ / 2 := by
    have : (CY * SH + SY) * (16 * κ * r * CH) = κ * ((CY * SH + SY) * (16 * r * CH)) := by
      ring
    rw [this]; exact c5
  obtain ⟨ε, c₀, C, U, U1, U2, crack, tip, dec, wake, hε, hbeh, hahe⟩ :=
    Sv.crack hb.ne' hκ hr hdon hμ hL hm1 hm2 hs1 hs2
  have hδ : 0 < s / 4 := by linarith
  have key := crack.uniform_wake_le (r := r) (ε := ε) (c₀ := c₀) hν.le
    (biharmonicForce_continuous (k + κ) k don)
    (tendsto_zero_of_exp_atTop hδ fun η => (dec η).1)
    (tendsto_zero_of_exp_atTop hδ fun η => (dec η).2) tip
    (tendsto_zero_of_exp_atBot hδ fun η hη => (wake η hη).1)
    (tendsto_zero_of_exp_atBot hδ fun η hη => (wake η hη).2)
  exact ⟨ε, c₀, C, s / 4, L, U, U1, U2, crack, hδ, tip, dec, wake, hε, hbeh, hahe, key⟩

end LatticeFracture
