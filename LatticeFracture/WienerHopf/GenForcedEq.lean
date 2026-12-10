/-
# The forced chain in real space, for an abstract tip solver

The same statements as in `ViscForcedEq`, for any linear tip solver `Sp`, `Sn` that returns a
pair of the base chain (`TipSolver`).  Instances: the mixed viscous solver (small stiffness
jump) and the supersonic solver `supP`, `supN` (zero viscosity, any softening).

For a bounded forcing `f` with compact support, continuous off a finite set, `Y = W + Z`
solves `b Y'' = k Δ₂Y - c Δ₂Y' - k_p Y₊ + κ Δ₂Y₊ + f` off the finite set and off `{-1, 0, 1}`.
-/
import LatticeFracture.WienerHopf.ViscForcedEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A linear tip solver: for every forcing transform of class `FClass` it returns a pair of
the base chain with the tail of the stiffness jump in the forcing. -/
structure TipSolver (k b kp c κ s ch : ℝ) (Sp Sn : (ℂ → ℂ) → ℂ → ℂ) (cF cP cN : ℝ → ℝ) :
    Prop where
  hk : 0 < k
  hb : 0 < b
  hkp : 0 < kp
  hc : 0 ≤ c
  hκ : 0 ≤ κ
  hs : 0 < s
  hsh : s ≤ 1 / 4
  pair : ∀ {F : ℂ → ℂ} {Nf : ℝ}, FClass F s Nf →
    ViscPair k b kp c s ch (fun ξ => F ξ - κ * (2 * (1 - Complex.cos ξ)) * Sp F ξ)
      (Sp F) (Sn F) (cF Nf) (cP Nf) (cN Nf)

/-- Transform of the bonded part of `Z`. -/
noncomputable def GZP (k b kp c κ : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) : ℂ → ℂ :=
  Sp (FZ k b kp c κ f)

/-- The wake numerator of `Z`. -/
noncomputable def GZN (k b kp c κ : ℝ) (Sn : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) : ℂ → ℂ :=
  Sn (FZ k b kp c κ f)

/-- The forcing of `Z` as a pair of the base chain. -/
noncomputable def GZF (k b kp c κ : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) : ℂ → ℂ :=
  fun ξ => FZ k b kp c κ f ξ - κ * (2 * (1 - Complex.cos ξ)) * GZP k b kp c κ Sp f ξ

/-- The remainder `Z`. -/
noncomputable def GZc (k b kp c κ s : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f)

/-- Its derivative. -/
noncomputable def GZ1c (k b kp c κ s : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) : ℝ → ℂ :=
  U1cG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f)

/-- The forced solution `Y = W + Z`. -/
noncomputable def GYc (k b kp c κ s : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  Wk b f η + GZc k b kp c κ s Sp f η

/-- Its derivative. -/
noncomputable def GY1c (k b kp c κ s : ℝ) (Sp : (ℂ → ℂ) → ℂ → ℂ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  W1k b f η + GZ1c k b kp c κ s Sp f η

section

variable {k b kp c κ s ch : ℝ} {Sp Sn : (ℂ → ℂ) → ℂ → ℂ} {cF cP cN : ℝ → ℝ}
  (M : TipSolver k b kp c κ s ch Sp Sn cF cP cN)
  {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
  (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η)
include M h hS hc

/-- The remainder is a pair of the base chain. -/
theorem TipSolver.zpair :
    ViscPair k b kp c s ch (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f)
      (GZN k b kp c κ Sn f)
      (cF (fzC k b kp c κ * (Mf * Real.exp ℓ)))
      (cP (fzC k b kp c κ * (Mf * Real.exp ℓ)))
      (cN (fzC k b kp c κ * (Mf * Real.exp ℓ))) :=
  M.pair (h.FZ_class M.hk.le M.hb M.hkp.le M.hc M.hκ hS hc (by linarith [M.hsh]))

set_option maxHeartbeats 1600000 in
/-- The integrated forcing of `Z` in real space. -/
theorem TipSolver.LamG_eq (η : ℝ) :
    LamG s (GZF k b kp c κ Sp f) η
      = -(b * invT (fun ξ => What b f ξ / (I * ξ)) (-(s / 4)) η)
        - k * (2 * invT (fun ξ => What b f ξ / (I * ξ)) (-(s / 4)) η
            - invT (fun ξ => What b f ξ / (I * ξ)) (-(s / 4)) (η + 1)
            - invT (fun ξ => What b f ξ / (I * ξ)) (-(s / 4)) (η + -1))
        - c * (2 * Wk b f η - Wk b f (η + 1) - Wk b f (η + -1))
        - kp * tailP (Wk b f) (max η 0)
        - κ * (2 * tailP (Wk b f) (max η 0) - tailP (Wk b f) (max (η + 1) 0)
            - tailP (Wk b f) (max (η + -1) 0))
        - κ * (2 * (V0G s (GZP k b kp c κ Sp f) - VcG s (GZP k b kp c κ Sp f) η)
            - (V0G s (GZP k b kp c κ Sp f) - VcG s (GZP k b kp c κ Sp f) (η + 1))
            - (V0G s (GZP k b kp c κ Sp f) - VcG s (GZP k b kp c κ Sp f) (η + -1))) := by
  have G := M.zpair h hS hc
  have hs := M.hs
  have hsh := M.hsh
  have hb := M.hb
  have hy0 : -(s / 4) < 0 := by linarith
  have hy1 : -(1 / 2) ≤ -(s / 4) := by linarith
  have hy : |(-(s / 4))| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hM := h.nonneg
  have LW := h.What_lineBdd hb hS hc hy
  have L1 := LW.div_I hy0.ne
  obtain ⟨c1, -⟩ := h.Wk_continuous b
  obtain ⟨e1, -⟩ := h.Wk_expBdd hb
  have hK : 0 ≤ 5 * (Mf / b * Real.exp ℓ) := by positivity
  have LT : LineBdd (fun ξ => lap (Wk b f) ξ / (I * ξ)) (-(s / 4))
      (4 * (5 * (Mf / b * Real.exp ℓ)) * (1 + 1 / |(-(s / 4))|)) := by
    refine lineBdd_plus_div hy1 hy0 hK
      (fun ξ hξ => lap_differentiableAt c1 e1 (by rw [hξ]; linarith)) (fun ξ hξ => ?_)
    have hn := half_le_norm_add_I (ξ := ξ) (by rw [hξ]; exact hy1)
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact h.lap_Wk_le hb hS hc (by rw [hξ]; exact hy1)
  have L4 := G.lineBdd_Up
  obtain ⟨C1m, L1m⟩ := L1.m_mul
  obtain ⟨CWm, LWm⟩ := LW.m_mul
  obtain ⟨CTm, LTm⟩ := LT.m_mul
  obtain ⟨C4m, L4m⟩ := L4.m_mul
  obtain ⟨Rhs, hRhs⟩ : ∃ R : ℂ → ℂ, R = fun ξ => (-(b : ℂ)) * (What b f ξ / (I * ξ))
          + (-(k : ℂ)) * ((2 * (1 - Complex.cos ξ)) * (What b f ξ / (I * ξ)))
          + (-(c : ℂ)) * ((2 * (1 - Complex.cos ξ)) * What b f ξ)
          + (-(kp : ℂ)) * (lap (Wk b f) ξ / (I * ξ))
          + (-(κ : ℂ)) * ((2 * (1 - Complex.cos ξ)) * (lap (Wk b f) ξ / (I * ξ))
              + (2 * (1 - Complex.cos ξ)) * (GZP k b kp c κ Sp f ξ / (I * ξ))) := ⟨_, rfl⟩
  have e : ∀ x : ℝ, (fun ξ => GZF k b kp c κ Sp f ξ / (I * ξ)) (x + (-(s / 4) : ℝ) * I)
      = Rhs (x + (-(s / 4) : ℝ) * I) := by
    intro x
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x : ℂ) + (-(s / 4) : ℝ) * I := ⟨_, rfl⟩
    have hζ0 : ζ ≠ 0 := by
      rw [hζ]; exact ne_zero_of_im (by rw [line_im]; exact hy0.ne)
    rw [hRhs]
    beta_reduce
    rw [← hζ]
    unfold GZF FZ
    field_simp
    ring
  have hH : ∀ x : ℝ, invT (fun ξ => GZP k b kp c κ Sp f ξ / (I * ξ)) (-(s / 4)) x
      = V0G s (GZP k b kp c κ Sp f) - VcG s (GZP k b kp c κ Sp f) x := by
    intro x; rw [G.VcG_eq x]; ring
  have hT : ∀ x : ℝ, invT (fun ξ => lap (Wk b f) ξ / (I * ξ)) (-(s / 4)) x
      = tailP (Wk b f) (max x 0) := fun x =>
    (tailP_inversion c1 e1 (by linarith) hy0 LT x).symm
  have hW : ∀ x : ℝ, invT (What b f) (-(s / 4)) x = Wk b f x := fun x =>
    (h.Wk_inv hb hS hc hy x).symm
  unfold LamG
  rw [invT_congr (G₁ := fun ξ => GZF k b kp c κ Sp f ξ / (I * ξ)) (G₂ := Rhs) e η, hRhs,
    invT_comb5 L1 L1m LWm LT (LTm.add L4m) (-(b : ℂ)) (-(k : ℂ)) (-(c : ℂ))
    (-(kp : ℂ)) (-(κ : ℂ)) η, invT_add LTm L4m η, invT_m L1 η, invT_m LW η, invT_m LT η,
    invT_m L4 η, hH, hH, hH, hT, hT, hT, hW, hW, hW]
  ring

set_option maxHeartbeats 1600000 in
/-- The forcing of `Z` in real space. -/
theorem TipSolver.LamG_hasDerivAt {η : ℝ} (h0 : η ≠ 0) (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) :
    HasDerivAt (LamG s (GZF k b kp c κ Sp f))
      (b * Wk b f η + k * (2 * Wk b f η - Wk b f (η + 1) - Wk b f (η + -1))
        - c * (2 * W1k b f η - W1k b f (η + 1) - W1k b f (η + -1))
        + kp * (if 0 < η then Wk b f η else 0)
        + κ * (2 * (if 0 < η then Wk b f η else 0) - (if 0 < η + 1 then Wk b f (η + 1) else 0)
            - (if 0 < η + -1 then Wk b f (η + -1) else 0))
        + κ * (2 * (if 0 < η then GZc k b kp c κ s Sp f η else 0)
            - (if 0 < η + 1 then GZc k b kp c κ s Sp f (η + 1) else 0)
            - (if 0 < η + -1 then GZc k b kp c κ s Sp f (η + -1) else 0))) η := by
  have G := M.zpair h hS hc
  have hs := M.hs
  have hsh := M.hsh
  have hb := M.hb
  have hy0 : -(s / 4) < 0 := by linarith
  have hy : |(-(s / 4))| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have LW := h.What_lineBdd hb hS hc hy
  have L1 := LW.div_I hy0.ne
  obtain ⟨c1, -⟩ := h.Wk_continuous b
  have L3 : LineBdd (fun ξ => -(I * ξ) * (What b f ξ / (I * ξ))) (-(s / 4))
      (‖(-1 : ℂ)‖ * (16 * (Mf * Real.exp ℓ) / b)) := by
    refine (LW.const_mul (-1)).congr fun x => ?_
    have hne : (x : ℂ) + (-(s / 4) : ℝ) * I ≠ 0 :=
      ne_zero_of_im (by rw [line_im]; exact hy0.ne)
    have hI : I * ((x : ℂ) + (-(s / 4) : ℝ) * I) ≠ 0 := mul_ne_zero I_ne_zero hne
    beta_reduce
    rw [neg_mul_div_cancel_of_ne hI]
    ring
  have da1 : ∀ x : ℝ, HasDerivAt (invT (fun ξ => What b f ξ / (I * ξ)) (-(s / 4)))
      (-Wk b f x) x := by
    intro x
    have hd := invT_hasDerivAt L1 L3 x
    have e : invT (fun ξ => -(I * ξ) * (What b f ξ / (I * ξ))) (-(s / 4)) x = -Wk b f x := by
      have e1 : ∀ t : ℝ, (fun ξ => -(I * ξ) * (What b f ξ / (I * ξ))) (t + (-(s / 4) : ℝ) * I)
          = (fun ξ => (-1 : ℂ) * What b f ξ) (t + (-(s / 4) : ℝ) * I) := by
        intro t
        have hne : (t : ℂ) + (-(s / 4) : ℝ) * I ≠ 0 :=
          ne_zero_of_im (by rw [line_im]; exact hy0.ne)
        have hI : I * ((t : ℂ) + (-(s / 4) : ℝ) * I) ≠ 0 := mul_ne_zero I_ne_zero hne
        beta_reduce
        rw [neg_mul_div_cancel_of_ne hI]; ring
      rw [invT_congr (G₁ := fun ξ => -(I * ξ) * (What b f ξ / (I * ξ)))
        (G₂ := fun ξ => (-1 : ℂ) * What b f ξ) e1 x, invT_const_mul, ← h.Wk_inv hb hS hc hy x]; ring
    rwa [e] at hd
  have dW : ∀ x : ℝ, HasDerivAt (Wk b f) (W1k b f x) x := h.Wk_hasDerivAt hb.ne' hS hc
  have dT : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun η => tailP (Wk b f) (max η 0))
      (-(if 0 < x then Wk b f x else 0)) x := by
    intro x hx
    by_cases hx0 : 0 < x
    · rw [if_pos hx0]
      have hev : (fun η => tailP (Wk b f) (max η 0)) =ᶠ[𝓝 x] tailP (Wk b f) := by
        filter_upwards [lt_mem_nhds hx0] with t ht
        rw [max_eq_left ht.le]
      exact (tailP_hasDerivAt c1 x).congr_of_eventuallyEq hev
    · rw [if_neg hx0, neg_zero]
      have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx
      have hev : (fun η => tailP (Wk b f) (max η 0)) =ᶠ[𝓝 x] fun _ => tailP (Wk b f) 0 := by
        filter_upwards [gt_mem_nhds hx'] with t ht
        rw [max_eq_right ht.le]
      exact (hasDerivAt_const x _).congr_of_eventuallyEq hev
  have dH : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun η => V0G s (GZP k b kp c κ Sp f)
        - VcG s (GZP k b kp c κ Sp f) η)
      (-(if 0 < x then GZc k b kp c κ s Sp f x else 0)) x := fun x hx =>
    (G.VcG_hasDerivAt hx).const_sub _
  have hall := ((((((da1 η).const_mul (b : ℂ)).neg.sub
    ((hasDerivAt_m (da1 η) (da1 (η + 1)) (da1 (η + -1))).const_mul (k : ℂ))).sub
    ((hasDerivAt_m (dW η) (dW (η + 1)) (dW (η + -1))).const_mul (c : ℂ))).sub
    ((dT η h0).const_mul (kp : ℂ))).sub
    ((hasDerivAt_m (dT η h0) (dT (η + 1) h1) (dT (η + -1) h2)).const_mul (κ : ℂ))).sub
    ((hasDerivAt_m (dH η h0) (dH (η + 1) h1) (dH (η + -1) h2)).const_mul (κ : ℂ))
  refine (hall.congr_of_eventuallyEq
    (Eventually.of_forall fun x => M.LamG_eq h hS hc x)).congr_deriv ?_
  ring

/-- `Y' = Y1`. -/
theorem TipSolver.Yc_hasDerivAt (η : ℝ) :
    HasDerivAt (GYc k b kp c κ s Sp f) (GY1c k b kp c κ s Sp f η) η :=
  (h.Wk_hasDerivAt M.hb.ne' hS hc η).add ((M.zpair h hS hc).UcG_hasDerivAt η)

set_option maxHeartbeats 1600000 in
/-- **The forced equation of motion.** -/
theorem TipSolver.Y1c_hasDerivAt {η : ℝ} (hη : η ∉ S) (h0 : η ≠ 0) (h1 : η + 1 ≠ 0)
    (h2 : η + -1 ≠ 0) :
    HasDerivAt (GY1c k b kp c κ s Sp f)
      ((k * (GYc k b kp c κ s Sp f (η + 1) - 2 * GYc k b kp c κ s Sp f η
            + GYc k b kp c κ s Sp f (η + -1))
        - c * (GY1c k b kp c κ s Sp f (η + 1) - 2 * GY1c k b kp c κ s Sp f η
            + GY1c k b kp c κ s Sp f (η + -1))
        - kp * (if 0 < η then GYc k b kp c κ s Sp f η else 0)
        + κ * ((if 0 < η + 1 then GYc k b kp c κ s Sp f (η + 1) else 0)
            - 2 * (if 0 < η then GYc k b kp c κ s Sp f η else 0)
            + (if 0 < η + -1 then GYc k b kp c κ s Sp f (η + -1) else 0))
        + f η) / b) η := by
  have G := M.zpair h hS hc
  have hb : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr M.hb.ne'
  have dW1 := (h.Wk_hasDerivAt_of_continuousAt M.hb.ne' (hc η hη)).2
  have dZ1 := G.U1cG_hasDerivAt h0 (M.LamG_hasDerivAt h hS hc h0 h1 h2)
  refine (dW1.add dZ1).congr_deriv ?_
  unfold GYc GY1c GZc GZ1c
  split_ifs <;> field_simp <;> ring

end

end LatticeFracture
