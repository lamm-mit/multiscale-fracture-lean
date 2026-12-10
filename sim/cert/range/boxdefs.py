# Lean definitions of the certificates of a box (file Defs.lean) from the literal bounds.
import sys, math
from fractions import Fraction
sys.path.insert(0, '/root/work/num/range')
from boxgen import BOX, nodes, G, OUTROOT
LIT = {
  'B0': dict(bx='1', br='2 / 10 ^ 15', be='367815 / 10 ^ 5',
             mm='1 - 87122 / 10 ^ 12', bsm='25 / 10 ^ 11', mp='1 + 86569 / 10 ^ 12', bsp='25 / 10 ^ 11',
             c1='104 / 10 ^ 7', c2='71 / 10 ^ 12', c3='14 / 10 ^ 16',
             b=['2184022827 / 10 ^ 9', '2028254560 / 10 ^ 9', '1656120847 / 10 ^ 9', '1388506916 / 10 ^ 9',
                '1232640374 / 10 ^ 9', '8763 / 10 ^ 4', '399 / 10 ^ 3'],
             C0='427', theta='612 / 1000', nu1='154 / 10', nu2='182 / 100', mu='36 / 10 ^ 5'),
}
def fl(t): x = t * 4.37 / 64; return (1 + x + x * x) ** 64
def defs(box):
    b = BOX[box]; L = LIT[box]; kp = b['sigma'] - b['kq']
    nd = {n: (a1, a2) for n, a1, a2 in nodes(box)}
    tm = b['tstar'] - b['delta']; tp = b['tstar'] + b['delta']
    bmax = b['Tc'] - tm + 3 * abs(kp) + abs(b['kq'])
    sa = -(-bmax // 3) + 1
    imp = ''.join(f'import LatticeFracture.Range.{box}.V{n}\n' for n in nd)
    nodedefs = ''.join(f'def N{n} : RPCert := ⟨par {a1} {a2}, V{n}⟩\n' for n, (a1, a2) in nd.items())
    def line(nm, t1, m, bs):
        return (f'def L{nm} : LCert :=\n  {{ n0 := N{nm}0, n1 := N{nm}1, n2 := N{nm}2, n3 := N{nm}3,\n'
                f'    τ1 := {t1} / 10 ^ 12, t21 := {b["Tc"] - t1} / 10 ^ 12, κq := {b["kq"]} / 10 ^ 12,\n'
                f'    κp := {kp} / 10 ^ 12, m := {m}, bx := {L["bx"]}, br := {L["br"]}, be := {L["be"]},\n'
                f'    bs := {bs}, c1 := {L["c1"]}, c2 := {L["c2"]}, c3 := {L["c3"]} }}\n')
    src = f'''/-
The certificates of the box `{box}` of periods: centre `{b["Tc"]} / 10^12`, half-width
`{3 * b["sigma"]} / 10^12` (crack speeds from `{float(Fraction(G, b["Tc"] + 3 * b["sigma"])):.10f}` to `{float(Fraction(G, b["Tc"] - 3 * b["sigma"])):.10f}`).  Line
certificates at the switch times `{tm} / 10^12` and `{tp} / 10^12` of the centre, with the
direction `({b["kq"]}, {kp}) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.{box}.LData
import LatticeFracture.Range.{box}.L4Data
import LatticeFracture.Range.{box}.L5Data
{imp}
namespace LatticeFracture.Range.{box}

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  {{ B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }}

{nodedefs}
{line("m", tm, L["mm"], L["bsm"])}
{line("p", tp, L["mp"], L["bsp"])}
def Q : RCPar :=
  {{ toRPar := par {tm} {b["Tc"] - tm}, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := {box}.L0,
    e1 := {box}.e0 }}

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [{", ".join(L["b"])}]

def Bx : BCert :=
  {{ Lm := Lm, Lp := Lp,
    C0 := {L["C0"]}, sa := {sa}, sb := 10 ^ 12, θ := {L["theta"]}, ν1 := {L["nu1"]}, ν2 := {L["nu2"]},
    μ := {L["mu"]} }}

end LatticeFracture.Range.{box}
'''
    open(OUTROOT + f'{box}/Defs.lean', 'w').write(src)
    tmax = (tm + 3 * abs(b['kq'])) / G
    print('bmax', bmax / G, 'fl(bmax)', fl(bmax / G))
    for th in (0.60, 0.61, 0.615, 0.62, 0.63): print(th, fl(th), fl(tmax - th) * 3.67815)
if __name__ == '__main__': defs(sys.argv[1])
