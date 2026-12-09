/-
# The bilinear viscous crack as a fixed point

Abstract step: given a linear solver for the mixed chain (stiffness `k` behind the tip
correction, extra stiffness `κ` on the bonded half line) with bounds linear in the forcing,
the nonlinear correction of the bilinear force law is found by the contraction principle on
bounded continuous functions, composed with the projection onto a finite window.
-/
import LatticeFracture.WienerHopf.BilinearForcing
import LatticeFracture.WienerHopf.ViscWT

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Right-hand side of the equation of motion of the mixed chain with forcing `φ`. -/
noncomputable def mixRhs (k b kp c κ : ℝ) (U U1 : ℝ → ℂ) (φ : ℂ) (η : ℝ) : ℂ :=
  (k * (U (η + 1) - 2 * U η + U (η + -1))
    - c * (U1 (η + 1) - 2 * U1 η + U1 (η + -1))
    - kp * (if 0 < η then U η else 0)
    + κ * ((if 0 < η + 1 then U (η + 1) else 0) - 2 * (if 0 < η then U η else 0)
        + (if 0 < η + -1 then U (η + -1) else 0))
    + φ) / b

/-- A linear solver of the mixed chain: a homogeneous solution `H` with tip value `1` and a
solution operator `Y` for compact forcings, with bounds linear in the size of the forcing. -/
structure MixSolver (k b kp c κ L δ : ℝ) (H H1 : ℝ → ℂ) (Y Y1 : (ℝ → ℂ) → ℝ → ℂ)
    (aH cH : ℂ) (aY cY : (ℝ → ℂ) → ℂ) (CH SH DH CY SY DY : ℝ) : Prop where
  hδ : 0 < δ
  hCH : 0 ≤ CH
  hSH : 0 ≤ SH
  hDH : 0 ≤ DH
  hCY : 0 ≤ CY
  hSY : 0 ≤ SY
  hDY : 0 ≤ DY
  H0 : H 0 = 1
  H_deriv : ∀ η, HasDerivAt H (H1 η) η
  H1_cont : Continuous H1
  H_eq : ∀ η : ℝ, η ≠ 0 → η + 1 ≠ 0 → η + -1 ≠ 0 →
    HasDerivAt H1 (mixRhs k b kp c κ H H1 0 η) η
  H_win : ∀ x, -(L + 1) ≤ x → ‖H x‖ ≤ CH
  H_str : ∀ x, ‖H (x + 1) - H x‖ ≤ SH
  H_dec : ∀ η, ‖H η‖ ≤ DH * Real.exp (-δ * η) ∧ ‖H1 η‖ ≤ DH * Real.exp (-δ * η)
  H_wake : ∀ η, η ≤ 0 → ‖H η - (aH * η + cH)‖ ≤ DH * Real.exp (δ * η) ∧
    ‖H1 η - aH‖ ≤ DH * Real.exp (δ * η)
  Y_deriv : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ η, HasDerivAt (Y f) (Y1 f η) η
  Y1_cont : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → Continuous (Y1 f)
  Y_eq : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ η : ℝ, η ∉ S → η ≠ 0 → η + 1 ≠ 0 → η + -1 ≠ 0 →
    HasDerivAt (Y1 f) (mixRhs k b kp c κ (Y f) (Y1 f) (f η) η) η
  Y_win : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ x, -(L + 1) ≤ x → ‖Y f x‖ ≤ CY * Mf
  Y_str : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ x, ‖Y f (x + 1) - Y f x‖ ≤ SY * Mf
  Y_dec : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ η, ‖Y f η‖ ≤ DY * Mf * Real.exp (-δ * η) ∧
      ‖Y1 f η‖ ≤ DY * Mf * Real.exp (-δ * η)
  Y_wake : ∀ {f : ℝ → ℂ} {Mf : ℝ} {S : Set ℝ}, CForce f L Mf → S.Finite →
    (∀ η : ℝ, η ∉ S → ContinuousAt f η) → ∀ η, η ≤ 0 →
      ‖Y f η - (aY f * η + cY f)‖ ≤ DY * Mf * Real.exp (δ * η) ∧
      ‖Y1 f η - aY f‖ ≤ DY * Mf * Real.exp (δ * η)
  Y_lin : ∀ {f g : ℝ → ℂ} {Mf Mg : ℝ} {S S' : Set ℝ}, CForce f L Mf → CForce g L Mg →
    S.Finite → (∀ η : ℝ, η ∉ S → ContinuousAt f η) → S'.Finite →
    (∀ η : ℝ, η ∉ S' → ContinuousAt g η) → ∀ η, Y (fun t => f t - g t) η = Y f η - Y g η

set_option maxHeartbeats 3200000 in
/-- **The bilinear viscous crack from a linear solver.**  If the homogeneous solution, scaled
to the tip value `-r`, has bonds beyond `d_on` by a margin `μ` behind `-L` and below `d_on`
by the same margin ahead of `L - 1`, and the stiffness jump `κ` is small compared with the
solver constants, then the bilinear lattice has a steady crack with tip value `-r`, decay
ahead, a flat wake with strain above `d_on`. -/
theorem MixSolver.crack {k m kp w ν κ L δ don r μ : ℝ} {H H1 : ℝ → ℂ}
    {Y Y1 : (ℝ → ℂ) → ℝ → ℂ} {aH cH : ℂ} {aY cY : (ℝ → ℂ) → ℂ} {CH SH DH CY SY DY : ℝ}
    (Sv : MixSolver k (m * w ^ 2) kp (ν * w) κ L δ H H1 Y Y1 aH cH aY cY CH SH DH CY SY DY)
    (hb : m * w ^ 2 ≠ 0) (hκ : 0 ≤ κ) (hr : 0 < r) (hdon : 0 < don) (hμ : 0 < μ) (hL : 1 ≤ L)
    (hm1 : ∀ x, x ≤ -L → don + μ ≤ -r * (H (x + 1) - H x).re)
    (hm2 : ∀ x, L - 1 ≤ x → -r * (H (x + 1) - H x).re ≤ don - μ)
    (hs1 : 8 * κ * CY * (CH + 1) ≤ 1 / 2)
    (hs2 : (CY * SH + SY) * (16 * κ * r * CH) ≤ μ / 2) :
    ∃ (ε c₀ C : ℝ) (U U1 U2 : ℝ → ℝ),
      SteadyViscousCrack (biharmonic (k + κ) k don hdon.le) m kp w ν U U1 U2 ∧ U 0 = -r ∧
      (∀ η, |U η| ≤ C * Real.exp (-δ * η) ∧ |U1 η| ≤ C * Real.exp (-δ * η)) ∧
      (∀ η, η ≤ 0 → |U η - (ε * η + c₀)| ≤ C * Real.exp (δ * η) ∧
        |U1 η - ε| ≤ C * Real.exp (δ * η)) ∧
      don < ε ∧ (∀ x, x ≤ -L → don ≤ U (x + 1) - U x) ∧
      (∀ x, L - 1 ≤ x → U (x + 1) - U x ≤ don) := by
  classical
  have hL0 : 0 ≤ L := by linarith
  have hδ := Sv.hδ
  have hCH := Sv.hCH
  have hSH := Sv.hSH
  have hDH := Sv.hDH
  have hCY := Sv.hCY
  have hSY := Sv.hSY
  have hDY := Sv.hDY
  have cf : ∀ u : BoundedContinuousFunction ℝ ℝ, CForce (cutF κ don L u) L (8 * κ * ‖u‖) :=
    fun u => cutF_cforce hκ hdon.le hL0 u.continuous (fun x => by
      have := u.norm_coe_le_norm x
      rwa [Real.norm_eq_abs] at this)
  have hfin := cutF_finite L
  have cc : ∀ u : BoundedContinuousFunction ℝ ℝ, ∀ η : ℝ, η ∉ ({-L, L, -1, 0, 1} : Set ℝ) →
      ContinuousAt (cutF κ don L u) η := fun u η hη => cutF_continuousAt hL0 u.continuous hη
  have h0w : -(L + 1) ≤ (0 : ℝ) := by linarith
  obtain ⟨tot, htot⟩ : ∃ tot : BoundedContinuousFunction ℝ ℝ → ℝ → ℂ, ∀ u x, tot u x =
      -((r : ℂ) + Y (cutF κ don L u) 0) * H x + Y (cutF κ don L u) x := ⟨_, fun _ _ => rfl⟩
  have cH0 : Continuous H := continuous_iff_continuousAt.mpr fun x => (Sv.H_deriv x).continuousAt
  have tot_cont : ∀ u, Continuous (tot u) := by
    intro u
    have e : tot u = fun x => -((r : ℂ) + Y (cutF κ don L u) 0) * H x + Y (cutF κ don L u) x :=
      funext (htot u)
    rw [e]
    have c2 : Continuous (Y (cutF κ don L u)) := continuous_iff_continuousAt.mpr fun x =>
      (Sv.Y_deriv (cf u) hfin (cc u) x).continuousAt
    exact (continuous_const.mul cH0).add c2
  have tot_le : ∀ u x, -(L + 1) ≤ x → ‖tot u x‖ ≤ r * CH + 8 * κ * CY * (CH + 1) * ‖u‖ := by
    intro u x hx
    rw [htot]
    have y0 := Sv.Y_win (cf u) hfin (cc u) 0 h0w
    have yx := Sv.Y_win (cf u) hfin (cc u) x hx
    have hx' := Sv.H_win x hx
    have hl : ‖-((r : ℂ) + Y (cutF κ don L u) 0)‖ ≤ r + CY * (8 * κ * ‖u‖) := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      linarith
    have hpos : 0 ≤ r + CY * (8 * κ * ‖u‖) := by positivity
    calc ‖-((r : ℂ) + Y (cutF κ don L u) 0) * H x + Y (cutF κ don L u) x‖
        ≤ ‖-((r : ℂ) + Y (cutF κ don L u) 0)‖ * ‖H x‖ + ‖Y (cutF κ don L u) x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ (r + CY * (8 * κ * ‖u‖)) * CH + CY * (8 * κ * ‖u‖) :=
          add_le_add (mul_le_mul hl hx' (norm_nonneg _) hpos) yx
      _ = r * CH + 8 * κ * CY * (CH + 1) * ‖u‖ := by ring
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, ∀ x, cl x = max (-(L + 1)) (min x (L + 1)) :=
    ⟨_, fun _ => rfl⟩
  have cl_cont : Continuous cl := by
    have e : cl = fun x => max (-(L + 1)) (min x (L + 1)) := funext hcl
    rw [e]
    exact continuous_const.max (continuous_id.min continuous_const)
  have cl_ge : ∀ x, -(L + 1) ≤ cl x := fun x => by rw [hcl]; exact le_max_left _ _
  have cl_id : ∀ x, |x| ≤ L + 1 → cl x = x := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    rw [hcl, min_eq_left h2, max_eq_right h1]
  obtain ⟨T, hT⟩ : ∃ T : BoundedContinuousFunction ℝ ℝ → BoundedContinuousFunction ℝ ℝ,
      ∀ u x, T u x = (tot u (cl x)).re :=
    ⟨fun u => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (tot u (cl x)).re)
      (Complex.continuous_re.comp ((tot_cont u).comp cl_cont))
      (r * CH + 8 * κ * CY * (CH + 1) * ‖u‖)
      (fun x => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (tot_le u _ (cl_ge x))), fun u x => rfl⟩
  have tot_sub : ∀ u v x, -(L + 1) ≤ x →
      ‖tot u x - tot v x‖ ≤ 8 * κ * CY * (CH + 1) * dist u v := by
    intro u v x hx
    have hd : ∀ t, |u t - v t| ≤ dist u v := fun t => by
      have := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) t
      rwa [Real.dist_eq] at this
    have cd : CForce (fun t => cutF κ don L u t - cutF κ don L v t) L (8 * κ * dist u v) :=
      (cf u).sub_of_bound (cf v) (fun t => cutF_sub_le hκ hd t)
    have ccd : ∀ η : ℝ, η ∉ ({-L, L, -1, 0, 1} : Set ℝ) →
        ContinuousAt (fun t => cutF κ don L u t - cutF κ don L v t) η :=
      fun η hη => (cc u η hη).sub (cc v η hη)
    have lin := Sv.Y_lin (cf u) (cf v) hfin (cc u) hfin (cc v)
    have y0 := Sv.Y_win cd hfin ccd 0 h0w
    have yx := Sv.Y_win cd hfin ccd x hx
    rw [lin] at y0 yx
    have hx' := Sv.H_win x hx
    rw [htot, htot]
    have e : (-((r : ℂ) + Y (cutF κ don L u) 0) * H x + Y (cutF κ don L u) x
        - (-((r : ℂ) + Y (cutF κ don L v) 0) * H x + Y (cutF κ don L v) x))
        = -(Y (cutF κ don L u) 0 - Y (cutF κ don L v) 0) * H x
          + (Y (cutF κ don L u) x - Y (cutF κ don L v) x) := by ring
    rw [e]
    have hpos : 0 ≤ CY * (8 * κ * dist u v) := by
      have := dist_nonneg (x := u) (y := v)
      positivity
    calc ‖-(Y (cutF κ don L u) 0 - Y (cutF κ don L v) 0) * H x
          + (Y (cutF κ don L u) x - Y (cutF κ don L v) x)‖
        ≤ ‖Y (cutF κ don L u) 0 - Y (cutF κ don L v) 0‖ * ‖H x‖
          + ‖Y (cutF κ don L u) x - Y (cutF κ don L v) x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_neg]
      _ ≤ CY * (8 * κ * dist u v) * CH + CY * (8 * κ * dist u v) :=
          add_le_add (mul_le_mul y0 hx' (norm_nonneg _) hpos) yx
      _ = 8 * κ * CY * (CH + 1) * dist u v := by ring
  have hC : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have e : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    have hdn := dist_nonneg (x := u) (y := v)
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
    rw [hT, hT, Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((tot_sub u v _ (cl_ge x)).trans
      (mul_le_mul_of_nonneg_right hs1 hdn))
  obtain ⟨u, hu⟩ : ∃ u, T u = u := ⟨ContractingWith.fixedPoint T hC, hC.fixedPoint_isFixedPt⟩
  have hux : ∀ x, u x = (tot u (cl x)).re := fun x => by rw [← hT, hu]
  have hun : ‖u‖ ≤ 2 * r * CH := by
    have h1 : ‖u‖ ≤ r * CH + 1 / 2 * ‖u‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      rw [hux x, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ((tot_le u _ (cl_ge x)).trans ?_)
      have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg u)
      linarith
    linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = cutF κ don L u := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, Mf = 8 * κ * ‖u‖ := ⟨_, rfl⟩
  have cg : CForce g L Mf := by rw [hg, hMf]; exact cf u
  have cgc : ∀ η : ℝ, η ∉ ({-L, L, -1, 0, 1} : Set ℝ) → ContinuousAt g η := by
    rw [hg]; exact cc u
  have hMf0 : 0 ≤ Mf := by rw [hMf]; positivity
  have hMf1 : Mf ≤ 16 * κ * r * CH := by
    rw [hMf]
    have := mul_le_mul_of_nonneg_left hun (by positivity : (0 : ℝ) ≤ 8 * κ)
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = -((r : ℂ) + Y g 0) := ⟨_, rfl⟩
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, ∀ x, Uc x = lam * H x + Y g x := ⟨_, fun _ => rfl⟩
  obtain ⟨U1c, hU1c⟩ : ∃ U1c : ℝ → ℂ, ∀ x, U1c x = lam * H1 x + Y1 g x := ⟨_, fun _ => rfl⟩
  have hUcf : Uc = fun x => lam * H x + Y g x := funext hUc
  have hU1cf : U1c = fun x => lam * H1 x + Y1 g x := funext hU1c
  have htU : ∀ x, tot u x = Uc x := fun x => by rw [htot, hUc, hlam, hg]
  have hwin : ∀ x, |x| ≤ L + 1 → u x = (Uc x).re := fun x hx => by
    rw [hux, cl_id x hx, htU]
  have hgU : g = cutF κ don L (fun x => (Uc x).re) := by rw [hg]; exact cutF_congr hwin
  have y0 : ‖Y g 0‖ ≤ CY * Mf := Sv.Y_win cg hfin cgc 0 h0w
  have hstr : ∀ x, |((Uc (x + 1)).re - (Uc x).re) - (-r * (H (x + 1) - H x).re)| ≤ μ / 2 := by
    intro x
    have e : ((Uc (x + 1)).re - (Uc x).re) - (-r * (H (x + 1) - H x).re)
        = (-(Y g 0 * (H (x + 1) - H x)) + (Y g (x + 1) - Y g x)).re := by
      rw [hUc, hUc, hlam]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.sub_im]
      ring
    rw [e]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hs := Sv.H_str x
    have ys := Sv.Y_str cg hfin cgc x
    have hpos : 0 ≤ CY * Mf := by positivity
    have hpos2 : 0 ≤ CY * SH + SY := by positivity
    calc ‖-(Y g 0 * (H (x + 1) - H x)) + (Y g (x + 1) - Y g x)‖
        ≤ ‖Y g 0‖ * ‖H (x + 1) - H x‖ + ‖Y g (x + 1) - Y g x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_mul]
      _ ≤ CY * Mf * SH + SY * Mf := add_le_add (mul_le_mul y0 hs (norm_nonneg _) hpos) ys
      _ = (CY * SH + SY) * Mf := by ring
      _ ≤ (CY * SH + SY) * (16 * κ * r * CH) := mul_le_mul_of_nonneg_left hMf1 hpos2
      _ ≤ μ / 2 := hs2
  have hbeh : ∀ x, x ≤ -L → don + μ / 2 ≤ (Uc (x + 1)).re - (Uc x).re := fun x hx => by
    have h1 := abs_le.mp (hstr x)
    have h2 := hm1 x hx
    linarith
  have hahe : ∀ x, L - 1 ≤ x → (Uc (x + 1)).re - (Uc x).re ≤ don - μ / 2 := fun x hx => by
    have h1 := abs_le.mp (hstr x)
    have h2 := hm2 x hx
    linarith
  have hgc : ∀ η, g η = ((corrF κ don (fun x => (Uc x).re) η : ℝ) : ℂ) := by
    intro η
    rw [hgU]
    unfold cutF
    split_ifs with hη
    · rfl
    · rw [not_le] at hη
      have hz : corrF κ don (fun x => (Uc x).re) η = 0 := by
        simp only [corrF]
        rcases lt_abs.mp hη with h | h
        · have b1 := hahe η (by linarith)
          have b2 := hahe (η + -1) (by linarith)
          rw [show η + -1 + 1 = η by ring] at b2
          rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
            min_eq_left (by linarith), min_eq_left (by linarith)]
          ring
        · have b1 := hbeh η (by linarith)
          have b2 := hbeh (η + -1) (by linarith)
          rw [show η + -1 + 1 = η by ring] at b2
          rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            min_eq_right (by linarith), min_eq_right (by linarith)]
          ring
      rw [hz, Complex.ofReal_zero]
  have hd1 : ∀ η, HasDerivAt Uc (U1c η) η := by
    intro η
    have := ((Sv.H_deriv η).const_mul lam).add (Sv.Y_deriv cg hfin cgc η)
    rw [hUcf, hU1c]
    exact this
  have hcont : Continuous U1c := by
    rw [hU1cf]
    exact (continuous_const.mul Sv.H1_cont).add (Sv.Y1_cont cg hfin cgc)
  have hd2 : ∀ η, η ∉ ({-L, L, -1, 0, 1} : Set ℝ) → η ≠ 0 → η + 1 ≠ 0 → η + -1 ≠ 0 →
      HasDerivAt U1c ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)
        + κ * ((if 0 < η + 1 then Uc (η + 1) else 0) - 2 * (if 0 < η then Uc η else 0)
            + (if 0 < η + -1 then Uc (η + -1) else 0))
        + ((corrF κ don (fun x => (Uc x).re) η : ℝ) : ℂ)) / ((m * w ^ 2 : ℝ) : ℂ)) η := by
    intro η hS h0 h1 h2
    have := ((Sv.H_eq η h0 h1 h2).const_mul lam).add (Sv.Y_eq cg hfin cgc η hS h0 h1 h2)
    rw [← hgc η]
    simp only [hUc, hU1c]
    rw [hU1cf]
    refine this.congr_deriv ?_
    simp only [mixRhs]
    split_ifs <;> ring
  obtain ⟨U2, crack⟩ : ∃ U2, SteadyViscousCrack (biharmonic (k + κ) k don hdon.le) m kp w ν
      (fun η => (Uc η).re) (fun η => (U1c η).re) U2 :=
    ⟨_, visc_assembly hdon.le hb hfin hd1 hcont hd2 (fun η => rfl)⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = ‖lam‖ * DH + DY * Mf := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have dec : ∀ η, |(Uc η).re| ≤ C1 * Real.exp (-δ * η) ∧
      |(U1c η).re| ≤ C1 * Real.exp (-δ * η) := by
    intro η
    obtain ⟨h1, h2⟩ := Sv.H_dec η
    obtain ⟨y1, y2⟩ := Sv.Y_dec cg hfin cgc η
    constructor
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [hUc]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hC1]
      have := mul_le_mul_of_nonneg_left h1 (norm_nonneg lam)
      linarith
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [hU1c]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hC1]
      have := mul_le_mul_of_nonneg_left h2 (norm_nonneg lam)
      linarith
  have wake : ∀ η, η ≤ 0 →
      |(Uc η).re - ((lam * aH + aY g).re * η + (lam * cH + cY g).re)| ≤ C1 * Real.exp (δ * η) ∧
      |(U1c η).re - (lam * aH + aY g).re| ≤ C1 * Real.exp (δ * η) := by
    intro η hη
    obtain ⟨h1, h2⟩ := Sv.H_wake η hη
    obtain ⟨y1, y2⟩ := Sv.Y_wake cg hfin cgc η hη
    constructor
    · have e : (Uc η).re - ((lam * aH + aY g).re * η + (lam * cH + cY g).re)
          = (lam * (H η - (aH * η + cH)) + (Y g η - (aY g * η + cY g))).re := by
        have e1 : ((lam * aH + aY g) * (η : ℂ) + (lam * cH + cY g)).re
            = (lam * aH + aY g).re * η + (lam * cH + cY g).re := by
          rw [Complex.add_re, Complex.re_mul_ofReal]
        rw [← e1, ← Complex.sub_re, hUc]
        congr 1
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, hC1]
      have := mul_le_mul_of_nonneg_left h1 (norm_nonneg lam)
      linarith
    · have e : (U1c η).re - (lam * aH + aY g).re
          = (lam * (H1 η - aH) + (Y1 g η - aY g)).re := by
        rw [← Complex.sub_re, hU1c]
        congr 1
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, hC1]
      have := mul_le_mul_of_nonneg_left h2 (norm_nonneg lam)
      linarith
  have hε : don < (lam * aH + aY g).re := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 8 * C1 / μ := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have htμ : μ * t = 8 * C1 := by rw [ht]; field_simp
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (-L) (-1 - t / δ) := ⟨_, rfl⟩
    have hx1 : x ≤ -L := by rw [hx]; exact min_le_left _ _
    have hx2 : x ≤ -1 - t / δ := by rw [hx]; exact min_le_right _ _
    have htd : 0 ≤ t / δ := by positivity
    have hx3 : δ * (x + 1) ≤ -t := by
      have h1 : δ * (x + 1) ≤ δ * (-(t / δ)) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have e : δ * (-(t / δ)) = -t := by field_simp
      linarith
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ * (x + 1)) := ⟨_, rfl⟩
    have hEpos : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hE1 : E * (t + 1) ≤ 1 := by
      have h1 : E ≤ Real.exp (-t) := by rw [hE]; exact Real.exp_le_exp.mpr hx3
      have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      calc E * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hCE : C1 * E ≤ μ / 8 := by
      have h1 : μ * (E * (t + 1)) ≤ μ * 1 := mul_le_mul_of_nonneg_left hE1 hμ.le
      have h2 : μ * t * E = 8 * C1 * E := by rw [htμ]
      have h3 := mul_pos hμ hEpos
      nlinarith
    have w1 := (wake (x + 1) (by linarith)).1
    have w0 := (wake x (by linarith)).1
    have hE0 : Real.exp (δ * x) ≤ E := by
      rw [hE]; exact Real.exp_le_exp.mpr (by nlinarith)
    rw [← hE] at w1
    have w0' := w0.trans (mul_le_mul_of_nonneg_left hE0 hC10)
    have b := hbeh x hx1
    obtain ⟨p1, q1⟩ := abs_le.mp w1
    obtain ⟨p0, q0⟩ := abs_le.mp w0'
    nlinarith
  refine ⟨(lam * aH + aY g).re, (lam * cH + cY g).re, C1, fun η => (Uc η).re,
    fun η => (U1c η).re, U2, crack, ?_, dec, wake, hε, fun x hx => ?_, fun x hx => ?_⟩
  · have e : -((r : ℂ) + Y g 0) * 1 + Y g 0 = ((-r : ℝ) : ℂ) := by push_cast; ring
    show (Uc 0).re = -r
    rw [hUc, Sv.H0, hlam, e, Complex.ofReal_re]
  · have := hbeh x hx
    show don ≤ (Uc (x + 1)).re - (Uc x).re
    linarith
  · have := hahe x hx
    show (Uc (x + 1)).re - (Uc x).re ≤ don
    linarith

end LatticeFracture
