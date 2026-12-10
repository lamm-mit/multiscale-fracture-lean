"""Generate WienerHopf/SupAhead.lean by text transforms of the soft-glue proofs
(SoftStrip mMu lemmas, SoftAdmissible3.mul_lap_le2, WeakProfile.Up_real, SoftAdmissible2.Up_re2)."""
D='/root/work/LatticeFracture/LatticeFracture/WienerHopf/'
def block(fn,start,end):
    L=open(D+fn).read().split('\n')
    i0=[i for i,l in enumerate(L) if l.startswith(start)][0]
    i1=[i for i,l in enumerate(L) if i>i0 and l.startswith(end)][0]
    return '\n'.join(L[i0:i1]).rstrip()
class T:
    def __init__(s,b): s.b=b
    def r(s,a,c,cnt=None):
        n=s.b.count(a); assert n>=1 and (cnt is None or n==cnt),(a,n); s.b=s.b.replace(a,c); return s
ELL='ellF k b kp ξ₁ ζ₁ β'; WS='wS k b kp ξ₁ ζ₁ β'
# ---- lorentz_den
lor=T(block('SoftStrip.lean','theorem lorentz_den','set_option maxHeartbeats 1600000 in'))
lor.r('theorem lorentz_den','theorem lorentz_den_gen')
# ---- mMu_diff
md=T(block('SoftStrip.lean','theorem WeakStrip.mMu_diff','theorem WeakStrip.mMu_bdd'))
md.r("theorem WeakStrip.mMu_diff {μ : ℝ} (hμ : 1 ≤ μ) : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →\n    DifferentiableAt ℂ (mMu (ellF k b kp ξ₁ ζ₁ β) (aCoef b kp ξ₁ ζ₁ β) μ) ξ := by",
"theorem mMu_diff_gen {ℓ : ℂ → ℂ} {σ₀ a μ : ℝ} (hσh : σ₀ ≤ 1 / 2) (hμ : 1 ≤ μ)\n    (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → DifferentiableAt ℂ ℓ ξ) : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →\n    DifferentiableAt ℂ (mMu ℓ a μ) ξ := by",1)
md.r('hξ.trans S.hσh','hξ.trans hσh').r('lorentz_den S him hμ','lorentz_den_gen him hμ')
md.r('((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ)','(a : ℂ)').r('(aCoef b kp ξ₁ ζ₁ β)','a').r(ELL+' ξ','ℓ ξ').r('('+ELL+')','ℓ').r('S.ell_diff ξ hξ','hd ξ hξ')
# ---- mMu_bdd
mb=T(block('SoftStrip.lean','theorem WeakStrip.mMu_bdd','end mu'))
mb.r("theorem WeakStrip.mMu_bdd {μ : ℝ} (hμ : 1 ≤ μ) : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →\n    ‖mMu (ellF k b kp ξ₁ ζ₁ β) (aCoef b kp ξ₁ ζ₁ β) μ ξ‖\n      ≤ (c * kp + |aCoef b kp ξ₁ ζ₁ β| * (8 / 3 * μ ^ 2)) / (1 + ξ.re ^ 2) := by",
"theorem mMu_bdd_gen {ℓ : ℂ → ℂ} {σ₀ a μ K₂ : ℝ} (hσh : σ₀ ≤ 1 / 2) (hμ : 1 ≤ μ)\n    (hm : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖ξ * (ℓ ξ + (a : ℂ) / (ξ ^ 2 + 1))‖ ≤ K₂ / (1 + ξ.re ^ 2)) :\n    ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →\n    ‖mMu ℓ a μ ξ‖ ≤ (K₂ + |a| * (8 / 3 * μ ^ 2)) / (1 + ξ.re ^ 2) := by",1)
mb.r('hξ.trans S.hσh','hξ.trans hσh').r("  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩\n  rw [← ha]\n","",1)
mb.r('lorentz_den S him hμ','lorentz_den_gen him hμ').r('lorentz_den S him (le_refl (1 : ℝ))','lorentz_den_gen him (le_refl (1 : ℝ))')
mb.r("  have e : mMu (ellF k b kp ξ₁ ζ₁ β) a μ ξ = mF k b kp ξ₁ ζ₁ β ξ\n","  have e : mMu ℓ a μ ξ = ξ * (ℓ ξ + (a : ℂ) / (ξ ^ 2 + 1))\n",1)
mb.r("    unfold mMu mF psiF\n    rw [← ha]\n    field_simp\n    ring","    unfold mMu\n    field_simp\n    ring",1)
mb.r('have hm := S.m_bdd ξ hξ','have hm := hm ξ hξ',1)
mb.r('  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_div]','  rw [norm_mul (a : ℂ), Complex.norm_real, Real.norm_eq_abs, add_div]',1)
# ---- mul_lap
ml=T(block('SoftAdmissible3.lean','theorem SoftData3.mul_lap_le2','/-- The root `β` is not small'))
ml.r("theorem SoftData3.mul_lap_le2 {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x : ℝ) :\n    ‖(x : ℂ) * lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 8.85 * (kp / k) := by",
"""theorem SupKData.mul_lap_le (x : ℝ) :
    ‖(x : ℂ) * lap (lamF (wS k b kp ξ₁ ζ₁ β)) x‖ ≤ 0.288 := by
  obtain ⟨σ, K, K₂, hσ, hσh, hσβ, hst⟩ := S.strip2
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  have hP : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 0.0653 := by
    have e1 : (fun x : ℝ => ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
      funext x; rw [S.wS_real, Complex.norm_real, Real.norm_eq_abs]
    rw [e1]; exact inv_two_pi_mul_le S.norm_A1.2 (by norm_num) (by norm_num)""",1)
ml.r("  have hκ := S.kappa_le2 hK\n  have hP := S.lam0_le2 hK\n","",1)
ml.r("S.norm_B12 hK","S.norm_B1",1).r("S.norm_B22 hK","S.norm_B2",1)
ml.r("  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩\n  have hκ0 : 0 < κ := by rw [hκd]; positivity\n  rw [← hκd] at hκ hP b1 c1 haA ⊢\n","",1)
ml.r("  have hdm := St.mMu_diff hμ1\n  have hbm := St.mMu_bdd hμ1\n  have key := mul_lap_identity St.hσ St.hσh hμ1 St.ell_diff St.ell_bdd hdm hbm x\n",
"""  have hdm := mMu_diff_gen (a := aCoef b kp ξ₁ ζ₁ β) hσh hμ1 hd
  have hbm := mMu_bdd_gen (ℓ := wS k b kp ξ₁ ζ₁ β) hσh hμ1 (fun ξ h => (hst ξ h).2.2.2.2)
  have key := mul_lap_identity hσ hσh hμ1 hd hb hdm hbm x
""",1)
ml.b=ml.b.replace(ELL,WS)
ml.r("S.ellF_real2 hK","S.wS_real").r("S.ellR_hasDerivAt2 hK","S.ellR_hasDerivAt").r("S.ellR_continuous2 hK","S.ellR_continuous")
ml.r("S.ellR1_continuous2 hK","S.ellR1_continuous").r("S.ellR_integrable2 hK","S.ellR_integrable").r("S.mul_ellR1_integrable2 hK","S.mul_ellR1_integrable")
ml.r("(7.32 * κ)","(0.2444 : ℝ)").r("(2.54 * κ)","(0.0986 : ℝ)").r("(5.07 * κ)","(0.1239 : ℝ)")
ml.r("((1.0122 * κ) ^ 2 * 77.92)","0.1208",1).r("((1.0122 * κ) ^ 2 * 311.3)","0.1906",1)
ml.r("    · rw [hμd]; nlinarith [sq_nonneg κ]","    · rw [hμd]; norm_num",2)
ml.r("lamF_L1_bound_L2_odd St.hσ hdm hbm hodd hg hgc hgi (S := 9 / 4) (by norm_num)\n    (by positivity : (0 : ℝ) < 2.54 * κ) (by positivity : (0 : ℝ) < 5.07 * κ) hN2 hQ2",
     "lamF_L1_bound_L2_odd hσ hdm hbm hodd hg hgc hgi (S := 1) (by norm_num)\n    (by norm_num : (0 : ℝ) < 0.0986) (by norm_num : (0 : ℝ) < 0.1239) hN2 hQ2",1)
ml.r("  have hs4 : Real.sqrt (9 / 4) = 3 / 2 := by\n    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)\n  rw [hs4] at hL","  rw [Real.sqrt_one] at hL",1)
ml.r("1.64 * κ","0.0653").r("0.001 * κ","0.000001")
assert 'κ' not in ml.b and 'hK' not in ml.b and 'St.' not in ml.b,[l for l in ml.b.split('\n') if 'κ' in l or 'hK' in l or 'St.' in l]
# ---- Up_real
ur=T(block('WeakProfile.lean','theorem WeakStrip.Up_real','set_option maxHeartbeats 1000000 in'))
ur.b=ur.b.replace(ELL,WS)
ur.r('theorem WeakStrip.Up_real','theorem SupKData.Up_real').r('LpW','LpS').r('S.W.hβ1','S.beta_le_one').r('S.W.hβ','S.hβ')
ur.b=ur.b.rstrip()
if ur.b.endswith('-/'): ur.b=ur.b[:ur.b.rindex('/--')].rstrip()
# ---- Up_re
up=T(block('SoftAdmissible2.lean','theorem WeakStrip.Up_re2','end strip'))
up.b=up.b.replace(ELL,WS)
up.r('theorem WeakStrip.Up_re2','theorem SupKData.Up_re').r('LpW','LpS').r('S.W.hβ','S.hβ').r('S.lap_zero_im','S.lap_zero_im')
out=f'''/-
# The steady crack for glue `k/10`: sign condition ahead of the tip

For `SupKData` (glue `k/10`, `0.81 k ≤ m w² ≤ 0.98 k`) the plus factor of the tip kernel
satisfies `|x ℓ₊(x)| ≤ 0.288` on the real axis; with `|ℓ₊| ≤ 0.079` the transform of the
profile ahead of the tip has nonnegative real part, so the steady crack of the harmonic chain
is admissible: no spring ahead of the tip reaches the snapping stretch.
(Generated by `gen_supahead.py` from the soft-glue proofs.)
-/
import LatticeFracture.WienerHopf.SupFar
import LatticeFracture.WienerHopf.SupWeight

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

{lor.b}

set_option maxHeartbeats 1600000 in
{md.b}

{mb.b}

/-- Variant of `lamF_conj` with evenness on the real axis only. -/
theorem lamF_conj_real {{ℓ : ℂ → ℂ}} (hr : ∀ x : ℝ, (starRingEnd ℂ) (ℓ x) = ℓ x)
    (he : ∀ x : ℝ, ℓ (-(x : ℂ)) = ℓ x) (s : ℝ) : (starRingEnd ℂ) (lamF ℓ s) = lamF ℓ s := by
  unfold lamF
  rw [map_mul, ← integral_conj]
  have h1 : (starRingEnd ℂ) (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [e, conj_ofReal]
  rw [h1]
  congr 1
  rw [← integral_neg_eq_self (fun x : ℝ => ℓ x * cexp (-(I * x * s))) volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [map_mul, hr, ← Complex.exp_conj]
  have e1 : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; rfl
  have e2 : (starRingEnd ℂ) (-(I * (x : ℂ) * (s : ℂ))) = -(I * -(x : ℂ) * s) := by
    simp only [map_neg, map_mul, conj_I, conj_ofReal]; ring
  rw [e1, he, e2]

variable {{k b kp ξ₁ ζ₁ β : ℝ}}

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

theorem SupKData.aCoef_abs : |aCoef b kp ξ₁ ζ₁ β| ≤ 0.2444 := by
  have hk := S.kd.hk
  have hb := S.kd.hb
  obtain ⟨h0, h1⟩ := S.p_bounds
  have h2 : 0 ≤ kp / b := div_nonneg S.kd.hkp.le hb.le
  have h3 : kp / b ≤ 0.2444 := by
    rw [div_le_iff₀ hb, S.kp_eq]; nlinarith [S.hb]
  unfold aCoef
  rw [abs_le]; constructor <;> linarith

/-- The decay rate ahead is not small. -/
theorem SupKData.beta_ge : 0.379 ≤ β := by
  have hk := S.kd.hk
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  have hq : β ^ 2 ≤ 1 := by nlinarith
  have h1 := Real.cosh_le_exp_half_sq β
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := β ^ 2 / 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h3 := (abs_le.mp h2).2
  have hroot := S.root
  have hb := S.hb
  have h4 : Real.cosh β - 1 ≤ β ^ 2 / 2 + (β ^ 2 / 2) ^ 2 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * k)
  have h6 := mul_le_mul_of_nonneg_right hb (sq_nonneg β)
  have h7 := mul_le_mul_of_nonneg_left hq (mul_nonneg hk.le (sq_nonneg β))
  have h8 : k * 0.144 ≤ k * β ^ 2 := by nlinarith [S.kp_eq]
  have h9 : 0.144 ≤ β ^ 2 := le_of_mul_le_mul_left h8 hk
  nlinarith

/-- The plus part is real at the origin. -/
theorem SupKData.lap_zero_im : (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).im = 0 :=
  lap_zero_im_of_conj (lamF_conj_real (fun x => by rw [S.wS_real, conj_ofReal])
    (fun x => by rw [← Complex.ofReal_neg, S.wS_real, S.wS_real, ellR_neg]))

set_option maxHeartbeats 3200000 in
/-- `x ℓ₊(x)` is at most `0.288` on the real axis. -/
{ml.b}

{ur.b}

set_option maxHeartbeats 1000000 in
/-- **Positivity.**  The real part of the transform of the profile ahead of the tip is
nonnegative on the real axis and bounded by a Lorentzian. -/
{up.b}

/-- Positivity, with the hypotheses discharged. -/
theorem SupKData.Up_re' (x : ℝ) :
    0 ≤ (Up (LpS k b kp ξ₁ ζ₁ β) x).re ∧
      (Up (LpS k b kp ξ₁ ζ₁ β) x).re ≤ 2 * Real.exp 2 * β ^ 2 / (x ^ 2 + β ^ 2) :=
  S.Up_re (fun x => (S.lap_le (ξ := (x : ℂ)) (by simp)).trans (by norm_num))
    (fun x => (S.mul_lap_le x).trans (by have := S.beta_ge; linarith)) x

end sup

section headline

variable {{k m w : ℝ}}

/-- **Admissibility of the steady crack for glue `k/10`.**  For every crack speed with
`0.81 k ≤ m w² ≤ 0.98 k`, pinning stiffness `k_p = k/10` and snapping stretch `r ≠ 0`, the
harmonic chain has a steady crack whose tip spring is at stretch `|r|` and whose springs ahead
of the tip are all strictly below `|r|`; the strain emitted behind the tip has the sign of `r`. -/
theorem glue_tenth_admissible_sign (hk : 0 < k) (hlo : 81 / 100 * k ≤ m * w ^ 2)
    (hhi : m * w ^ 2 ≤ 49 / 50 * k) {{kp : ℝ}} (hN : 10 * kp = k) {{r : ℝ}} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U ∧ 0 < ε * r := by
  have hkp : 0 < kp := by linarith
  have hhi' : m * w ^ 2 < k := by linarith
  have kd := kernelData_of_speed hk (by linarith : k / 4 ≤ m * w ^ 2) hhi' hkp
  obtain ⟨β, hβ, -, hroot⟩ := exists_beta hk hhi' hkp
  have S : SupKData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β :=
    ⟨kd, hβ, hroot, hlo, hhi, hN⟩
  obtain ⟨σ, B, Lm, WH, -⟩ := S.whData_le
  have hre := S.Up_re'
  exact WH.admissible_of_Up_sign hβ (fun x => (hre x).1) (fun x => (hre x).2) hr

end headline

end LatticeFracture
'''
open(D+'SupAhead.lean','w').write(out)
