# The union of the boxes: Range/Interval.lean
import sys, json
sys.path.insert(0, '/root/work/num/range')
from boxthm import bounds, OUTROOT, G, F
import math
NM = int(sys.argv[1]) if len(sys.argv) > 1 else 4; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 4
ks = [f'Bm{k}' for k in range(NM, 0, -1)] + ['B0'] + [f'Bp{k}' for k in range(1, NP + 1)]
N = len(ks)
B = [bounds(k) for k in ks]
for i in range(N - 1): assert B[i]['Ehi'] == B[i + 1]['Elo']
E0 = B[0]['Elo']; E9 = B[-1]['Ehi']
elo = min(b['e_lo'] for b in B); ehi = max(b['e_hi'] for b in B)
ulo = min(b['U_lo'] for b in B); uhi = max(b['U_hi'] for b in B)
WLO = math.ceil(F(G, E9) * 10**6); WHI = math.floor(F(G, E0) * 10**6)   # speeds in units of 10^-6
assert F(E0, G) <= F(10**6, WHI) and F(10**6, WLO) <= F(E9, G)
assert B[0]['Elo'] <= F(10**6, WHI) * G <= B[0]['Ehi'] and B[-1]['Elo'] <= F(10**6, WLO) * G <= B[-1]['Ehi']
concl = f'''∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ {elo} / 10 ^ 4 < ηs ∧ ηs < {ehi} / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ {ulo} / 10 ^ 5 < U 0 ∧ U 0 < {uhi} / 10 ^ 5'''
use = '''    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩'''
cases = ''
for i, k in enumerate(ks):
    lo = 'h1' if i == 0 else f'c{i}.le'
    if i < N - 1:
        cases += f'''  by_cases c{i + 1} : 1 / w ≤ ({B[i]['Ehi']} : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := {k}.crack_T w hw {lo} c{i + 1}
{use}
  push_neg at c{i + 1}
'''
    else:
        cases += f'''  obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := {k}.crack_T w hw {lo} h2
{use.replace("    exact", "  exact").replace("      by", "    by")}
'''
imports = '\n'.join(f'import LatticeFracture.Range.{k}.Box' for k in ks)
src = f'''/-
The supersonic crack for every speed of an interval, from the union of adjacent boxes of
periods (`Range/{ks[0]}` … `Range/{ks[-1]}`): periods `1 / w` from `{E0}/10^12` to `{E9}/10^12`,
which contains all speeds from `{WLO}/10^6` to `{WHI}/10^6`, that is Mach `{WLO*2/1e6:.5f}` to
`{WHI*2/1e6:.5f}` with respect to the sound speed `1/2` of the stretched (soft) chain.
-/
{imports}

namespace LatticeFracture.Range

open LatticeFracture

/-- The crack for every speed whose period lies in the union of the boxes. -/
theorem crack_of_period (w : ℝ) (hw : 0 < w) (h1 : ({E0} : ℝ) / 10 ^ 12 ≤ 1 / w)
    (h2 : 1 / w ≤ ({E9} : ℝ) / 10 ^ 12) :
    {concl} := by
{cases}
/-- **A steady supersonic crack exists at every speed from `{WLO/1e6:.6f}` to `{WHI/1e6:.6f}`**
(Mach `{WLO*2/1e6:.5f}` to `{WHI*2/1e6:.5f}`). -/
theorem supersonic_crack_exists_interval (w : ℝ) (h1 : {WLO} / 10 ^ 6 ≤ w)
    (h2 : w ≤ {WHI} / 10 ^ 6) :
    {concl} := by
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) h1
  refine crack_of_period w hw ?_ ?_
  · rw [le_div_iff₀ hw]; linarith only [h2]
  · rw [div_le_iff₀ hw]; linarith only [h1]

/-- **The breaking stretch varies across the interval.**  At the slow end `{WLO}/10^6` there is
a steady crack whose tip glue bond breaks at a stretch above `{-B[-1]['U_hi']/1e5}`, and at the fast end
`{WHI}/10^6` one whose tip glue bond breaks at a stretch below `{-B[0]['U_lo']/1e5}`. -/
theorem supersonic_breaking_stretch_ends :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) ({WLO} / 10 ^ 6)
        U U1 U2 ∧ U 0 < {B[-1]['U_hi']} / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) ({WHI} / 10 ^ 6)
        U U1 U2 ∧ {B[0]['U_lo']} / 10 ^ 5 < U 0) := by
  constructor
  · obtain ⟨U, U1, U2, -, cr, -, -, -, -, -, -, t2⟩ :=
      {ks[-1]}.crack_T ({WLO} / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨U, U1, U2, cr, t2⟩
  · obtain ⟨U, U1, U2, -, cr, -, -, -, -, -, t1, -⟩ :=
      {ks[0]}.crack_T ({WHI} / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨U, U1, U2, cr, t1⟩

end LatticeFracture.Range
'''
open(sys.argv[3] if len(sys.argv) > 3 else OUTROOT + 'Interval.lean', 'w').write(src)
print(E0, E9, elo, ehi, ulo, uhi, WLO, WHI, B[-1]['U_hi'], B[0]['U_lo'])
