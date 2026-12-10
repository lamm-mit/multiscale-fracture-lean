/-
# The linear problem of the supersonic crack has exactly one solution

`SupWH.linear_unique`: the homogeneous linear problem with a fixed crossing bond has only
the zero solution, for every stiffness ratio `k₁ < k`, every glue `k_p > 0` and every speed
that is supersonic for the soft chain (`k₁ < m w²`).  The proof is the energy argument of
`Fracture/EnergyUnique`; no smallness and no kernel estimate enters.

`supersonic_crack_of_signs`: hence the uniqueness hypothesis of
`supersonic_crack_of_uniqueness_and_signs` can be dropped.  What remains open for the
supersonic crack at a given speed is only the sign pattern of the bond strains.
-/
import LatticeFracture.WienerHopf.SuperFredholm
import LatticeFracture.Fracture.EnergyUnique

namespace LatticeFracture

open Complex Filter Topology Set

set_option maxHeartbeats 1600000 in
/-- **Uniqueness of the linear problem with a fixed crossing bond.** -/
theorem SupWH.linear_unique {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ}
    (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ < k) (hb : k₁ < b) (ηs : ℝ)
    {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf)
    (hc : ∀ η : ℝ, η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((linF (k - k₁) 0 ηs (fun x =>
      (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ)) (η : ℝ) :
    f η = 0 := by
  have hS := linF_finite ηs
  have M := W.tipSolver hK.le
  have hs := W.hs
  have hs4 : 0 < s / 4 := by linarith
  have hb0 : b ≠ 0 := W.hb.ne'
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ η : ℝ,
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η‖ ≤ C * Real.exp (-(s / 4) * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η‖ ≤ C * Real.exp (-(s / 4) * η) :=
    ⟨_, fun η => M.Yc_decay h hS hc (W.zpairS hK.le h hS hc) W.hV_upper η⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ η : ℝ, η ≤ 0 →
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η
          - (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0 * η
            + deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f) 0 * I)‖
        ≤ C' * Real.exp (s / 4 * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η
          - GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0‖ ≤ C' * Real.exp (s / 4 * η) :=
    ⟨_, fun η hη => M.Yc_wake h hS hc (W.zpairS hK.le h hS hc) W.hV_upper η hη⟩
  have hd1 := fun η => M.Yc_hasDerivAt h hS hc η
  have hc1 := M.Y1c_continuous h hS hc
  have hd2 := fun (η : ℝ) (hη : η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)) (h0 : η ≠ 0)
    (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) => M.Y1c_hasDerivAt h hS hc hη h0 h1 h2
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℂ,
      Y = GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℝ → ℂ,
      Y1 = GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℂ,
      Z0 = GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0 := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℂ,
      D0 = deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f) 0 := ⟨_, rfl⟩
  rw [← hY, ← hY1] at hC hC' hd1 hd2
  rw [← hY1] at hc1
  rw [← hZ0, ← hD0] at hC'
  rw [← hY] at hself
  have hexp0 : Tendsto (fun η : ℝ => C * Real.exp (-(s / 4) * η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => s / 4 * η) atTop atTop := tendsto_id.const_mul_atTop hs4
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun η => ?_
    simp only [Function.comp_apply, neg_mul]
  have hexp1 : Tendsto (fun η : ℝ => C' * Real.exp (s / 4 * η)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => s / 4 * η) atBot atBot := tendsto_id.const_mul_atBot hs4
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C'
    rw [mul_zero] at h2
    exact h2
  have hU0 : Tendsto (fun η => (Y η).re) atTop (𝓝 0) :=
    squeeze_zero_norm (fun η => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hC η).1) hexp0
  have hU1 : Tendsto (fun η => (Y1 η).re) atTop (𝓝 0) :=
    squeeze_zero_norm (fun η => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hC η).2) hexp0
  have hw0 : Tendsto (fun x => (Y x).re - (Z0.re * x + (D0 * I).re)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    have e : (Y η).re - (Z0.re * η + (D0 * I).re) = (Y η - (Z0 * η + D0 * I)).re := by
      simp
    rw [e, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hC' η hη).1
  have hw1 : Tendsto (fun x => (Y1 x).re - Z0.re) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    have e : (Y1 η).re - Z0.re = (Y1 η - Z0).re := by simp
    rw [e, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hC' η hη).2
  have hst : Tendsto (fun x => (Y (x + 1)).re - (Y x).re) atBot (𝓝 Z0.re) := by
    have hsh := tendsto_shift_atBot (g := fun x => (Y x).re - (Z0.re * x + (D0 * I).re)) 1 hw0
    have h2 := (hsh.sub hw0).add_const Z0.re
    rw [sub_zero, zero_add] at h2
    refine h2.congr fun x => ?_
    ring
  have hb1 : Tendsto (fun x => (Y1 x).re) atBot (𝓝 Z0.re) := by
    have := hw1.add_const Z0.re
    rw [zero_add] at this
    refine this.congr fun x => ?_
    ring
  -- the solution class
  have hsol : FixedSol k k₁ kp b ηs Z0.re ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)
      (fun η => (Y η).re) (fun η => (Y1 η).re) := by
    refine ⟨fun η => hasDerivAt_re (hd1 η), Complex.continuous_re.comp hc1, hS.countable, ?_,
      ?_, hU0, hU1, hb1, hst⟩
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      tauto
    · intro η hη
      have h0 : η ≠ 0 := fun e => hη (by simp [e])
      have h1 : η + 1 ≠ 0 := fun e => hη (by
        have : η = -1 := by linarith
        simp [this])
      have h2 : η + -1 ≠ 0 := fun e => hη (by
        have : η = 1 := by linarith
        simp [this])
      refine (hasDerivAt_re (hd2 η hη h0 h1 h2)).congr_deriv ?_
      rw [hself η]
      have e1 : η + -1 = η - 1 := by ring
      simp only [e1, linF, rhsS, kapS]
      rw [Complex.div_ofReal_re]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, apply_ite Complex.re, Complex.zero_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_zero]
      split_ifs <;> ring
  -- bounded
  obtain ⟨z0, -, zε⟩ := hsol.energy W.hkp hK hb hb0
  have hbdd : ∀ η, |(Y η).re| ≤ |C| + (|C'| + |(D0 * I).re|) := by
    intro η
    rcases le_total 0 η with hη | hη
    · have e1 : Real.exp (-(s / 4) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have := (Complex.abs_re_le_norm _).trans (hC η).1
      have e2 : C * Real.exp (-(s / 4) * η) ≤ |C| * 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg C))
      linarith [abs_nonneg C', abs_nonneg (D0 * I).re]
    · have e1 : Real.exp (s / 4 * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 := (Complex.abs_re_le_norm _).trans (hC' η hη).1
      have e2 : C' * Real.exp (s / 4 * η) ≤ |C'| * 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg C'))
      have e3 : (Y η - (Z0 * η + D0 * I)).re = (Y η).re - (D0 * I).re := by
        simp [zε]
      rw [e3] at h1
      have := abs_sub_abs_le_abs_sub (Y η).re (D0 * I).re
      linarith [abs_nonneg C]
  have hzero := fun x => hsol.eq_zero W.hkp W.hk₁.le hK hb hbdd x
  rw [hself η]
  have : (fun x => (Y x).re) = fun _ => (0 : ℝ) := funext hzero
  rw [this]
  simp [linF]

/-- **Supersonic crack from the sign pattern alone.**  For every crossing bond `ηs ≤ 0` the
linear problem has a solution (and only one); if its bond strains have the sign pattern of
the bilinear law it is a steady supersonic crack. -/
theorem supersonic_crack_of_signs {m kp w k k₁ ζ₁ s Bt q0 don ηs : ℝ}
    {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ (m * w ^ 2) kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ < k)
    (hb : k₁ < m * w ^ 2) (hdon : 0 ≤ don) (hηs : ηs ≤ 0) :
    ∃ f : ℝ → ℂ,
      (∀ η : ℝ, f η = ((linF (k - k₁) don ηs (fun x =>
        (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ)) ∧
      ((∀ x, ηs ≤ x →
        (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
          - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re ≤ don) →
       (∀ x, x < ηs → don ≤
        (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
          - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) →
       ∃ U2 : ℝ → ℝ, SteadyNonlinearCrack (biharmonic k k₁ don hdon) m kp w
        (fun η => (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
        (fun η => (GY1c k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
        U2) :=
  supersonic_crack_of_uniqueness_and_signs W hK.le hdon hηs
    fun _ _ hf hc hself => W.linear_unique hK hb ηs hf hc hself

end LatticeFracture
