/-
# From a complex forced solution to a steady crack of the bilinear viscous lattice

If a complex profile solves the mixed linear chain with a real forcing `f` off a finite set,
and `f` is exactly the nonlinear correction of the bilinear force law evaluated on the real
part, then the real part is a steady crack of the bilinear lattice with bond viscosity.
-/
import LatticeFracture.WienerHopf.ViscExistence
import LatticeFracture.WienerHopf.ViscW

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem hasDerivAt_of_punctured_real {f g : ℝ → ℝ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  set s : Set ℝ := {y | HasDerivAt f (g y) y} with hs
  have hdiff : DifferentiableOn ℝ f s := fun y hy =>
    (show HasDerivAt f (g y) y from hy).differentiableAt.differentiableWithinAt
  have hgt : s ∈ 𝓝[>] x := nhdsWithin_mono x (fun y hy => ne_of_gt hy) hd
  have hlt : s ∈ 𝓝[<] x := nhdsWithin_mono x (fun y hy => ne_of_lt hy) hd
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hf.continuousWithinAt hgt
    have : Tendsto g (𝓝[>] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr' _
    filter_upwards [hgt] with y hy
    exact (show HasDerivAt f (g y) y from hy).deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hf.continuousWithinAt hlt
    have : Tendsto g (𝓝[<] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr' _
    filter_upwards [hlt] with y hy
    exact (show HasDerivAt f (g y) y from hy).deriv.symm
  simpa using B.union A

/-- The bilinear force law is the soft spring plus a saturating correction. -/
theorem biharmonicForce_add (k κ don d : ℝ) :
    biharmonicForce (k + κ) k don d = k * d + κ * min d don := by
  unfold biharmonicForce
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (not_le.mp h).le]; ring

theorem continuousAt_pos_part {U : ℝ → ℝ} (hU : Continuous U) {η : ℝ} (hη : η ≠ 0) :
    ContinuousAt (fun y => if 0 < y then U y else 0) η := by
  rcases lt_or_gt_of_ne hη with h | h
  · have hev : (fun y => if 0 < y then U y else 0) =ᶠ[𝓝 η] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      rw [if_neg (not_lt.mpr hy.le)]
    exact continuousAt_const.congr hev.symm
  · have hev : (fun y => if 0 < y then U y else 0) =ᶠ[𝓝 η] U := by
      filter_upwards [lt_mem_nhds h] with y hy
      rw [if_pos hy]
    exact hU.continuousAt.congr hev.symm

set_option maxHeartbeats 1600000 in
/-- **Assembly.** -/
theorem visc_assembly {m kp w ν k κ don : ℝ} (hdon : 0 ≤ don) (hb : m * w ^ 2 ≠ 0)
    {Uc U1c : ℝ → ℂ} {f : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (hd1 : ∀ η, HasDerivAt Uc (U1c η) η) (hcont : Continuous U1c)
    (hd2 : ∀ η, η ∉ S → η ≠ 0 → η + 1 ≠ 0 → η + -1 ≠ 0 →
      HasDerivAt U1c ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)
        + κ * ((if 0 < η + 1 then Uc (η + 1) else 0) - 2 * (if 0 < η then Uc η else 0)
            + (if 0 < η + -1 then Uc (η + -1) else 0))
        + (f η : ℂ)) / ((m * w ^ 2 : ℝ) : ℂ)) η)
    (hf : ∀ η, f η = κ * (min ((Uc (η + 1)).re - (Uc η).re) don
        - min ((Uc η).re - (Uc (η + -1)).re) don
        - ((if 0 < η + 1 then (Uc (η + 1)).re else 0) - 2 * (if 0 < η then (Uc η).re else 0)
            + (if 0 < η + -1 then (Uc (η + -1)).re else 0)))) :
    SteadyViscousCrack (biharmonic (k + κ) k don hdon) m kp w ν (fun η => (Uc η).re)
      (fun η => (U1c η).re)
      (fun η => (viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) η
        - viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) (η - 1)
        - kp * (if 0 < η then (Uc η).re else 0)) / (m * w ^ 2)) := by
  have hUc : Continuous Uc := continuous_iff_continuousAt.mpr fun η => (hd1 η).continuousAt
  have hU : Continuous fun η => (Uc η).re := Complex.continuous_re.comp hUc
  have hU1 : Continuous fun η => (U1c η).re := Complex.continuous_re.comp hcont
  have hT : Continuous (viscTension (biharmonic (k + κ) k don hdon) (ν * w)
      (fun η => (Uc η).re) (fun η => (U1c η).re)) := by
    unfold viscTension
    have hF : Continuous (biharmonic (k + κ) k don hdon).force :=
      biharmonicForce_continuous (k + κ) k don
    exact (hF.comp ((hU.comp (continuous_id.add continuous_const)).sub hU)).sub
      (continuous_const.mul ((hU1.comp (continuous_id.add continuous_const)).sub hU1))
  have hre : ∀ η : ℝ, ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)
        + κ * ((if 0 < η + 1 then Uc (η + 1) else 0) - 2 * (if 0 < η then Uc η else 0)
            + (if 0 < η + -1 then Uc (η + -1) else 0))
        + (f η : ℂ)) / ((m * w ^ 2 : ℝ) : ℂ)).re
      = (viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) η
        - viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) (η - 1)
        - kp * (if 0 < η then (Uc η).re else 0)) / (m * w ^ 2) := by
    intro η
    have hforce : ∀ d : ℝ, (biharmonic (k + κ) k don hdon).force d = k * d + κ * min d don :=
      fun d => biharmonicForce_add k κ don d
    rw [Complex.div_ofReal_re, hf η]
    unfold viscTension
    rw [hforce, hforce]
    simp only [sub_add_cancel, ← sub_eq_add_neg]
    congr 1
    split_ifs <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im,
      zero_mul, mul_zero, sub_zero] <;>
    ring
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun η =>
      (viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) η
        - viscTension (biharmonic (k + κ) k don hdon) (ν * w) (fun η => (Uc η).re)
          (fun η => (U1c η).re) (η - 1)
        - kp * (if 0 < η then (Uc η).re else 0)) / (m * w ^ 2) := ⟨_, rfl⟩
  refine
    { deriv := fun η => hasDerivAt_re (hd1 η)
      deriv2 := fun η hη => ?_
      cont1 := hU1
      free := fun η hη => ?_
      bonded := fun η hη => ?_ }
  · have hd' : ∀ᶠ y in 𝓝[≠] η, HasDerivAt (fun η => (U1c η).re) (R y) y := by
      have hfin : (S ∪ {0, -1, 1}).Finite := hS.union (by simp)
      filter_upwards [eventually_notMem_finite hfin η] with y hy
      have hyS : y ∉ S := fun h => hy (Or.inl h)
      have hy0 : y ≠ 0 := fun h => hy (Or.inr (by simp [h]))
      have hy1 : y + 1 ≠ 0 := fun h => hy (Or.inr (by
        have : y = -1 := by linarith
        simp [this]))
      have hy2 : y + -1 ≠ 0 := fun h => hy (Or.inr (by
        have : y = 1 := by linarith
        simp [this]))
      have := hasDerivAt_re (hd2 y hyS hy0 hy1 hy2)
      rw [hre y] at this
      rw [hR]
      exact this
    have hRc : ContinuousAt R η := by
      rw [hR]
      refine ContinuousAt.div_const ?_ _
      exact ((hT.continuousAt).sub
        ((hT.comp (continuous_id.sub continuous_const)).continuousAt)).sub
        (continuousAt_const.mul (continuousAt_pos_part hU hη))
    have key := hasDerivAt_of_punctured_real hd' hU1.continuousAt hRc
    rw [hR] at key
    exact key
  · beta_reduce
    rw [if_neg (not_lt.mpr hη.le), mul_zero, sub_zero, mul_div_assoc', mul_div_cancel_left₀ _ hb]
  · beta_reduce
    rw [if_pos hη, mul_div_assoc', mul_div_cancel_left₀ _ hb]

end LatticeFracture
