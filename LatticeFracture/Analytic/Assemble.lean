/-
# Assembly tools: the bound system of a trial position in normalized form
-/
import LatticeFracture.Analytic.SysHarm
import LatticeFracture.Analytic.Normalize

namespace LatticeFracture

open Filter Topology

variable {k d κ1 κp b' : ℝ} {WkL WkU WnL WnU : ℝ → Prop} {Rest : ℝ → ℝ → Prop}
  {rh φ ε u0 : ℝ}
  {Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC mC' H0p tF cF1 cF2 cC1 cC2n : ℝ}

/-- Normalization of a bound system whose unknowns are not yet written as multiples of `d`. -/
theorem BoundSys.normalize'
    (S : BoundSys k (κ1 * k) (κp * k) (b' * k) d WkL WkU WnL WnU Rest rh φ ε u0
      Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC
      H0p tF cF1 cF2 cC1 (cC2n / k)) (hk : 0 < k) (hd : 0 < d) (hmC : mC = mC' * k) :
    BoundSys 1 κ1 κp b' 1 (fun g => WkL (g * d)) (fun g => WkU (g * d))
      (fun g => WnL (g * d)) (fun g => WnU (g * d)) (fun F dc => Rest (F * d) (dc * d))
      (rh / d) (φ / d) (ε / d) (u0 / d) Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF
      mC' H0p tF cF1 cF2 cC1 cC2n := by
  have e : ∀ x : ℝ, x / d * d = x := fun x => by field_simp
  subst hmC
  refine BoundSys.normalize ?_ hk hd
  rw [e, e, e, e]
  exact S

end LatticeFracture
