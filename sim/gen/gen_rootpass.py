"""Root pass: the numeric passes of the bound system with the crossing strain at the root (φ = 0).
usage: gen_rootpass.py name boxes.json npass
Emits Analytic/<name>.lean: BoundSys (normalized) with coefficient boxes and φ = 0 implies ranges of
the multiple, the wake strain, the window strain and the rest; or False if the boxes exclude a root.
(Built from the source of gen_pass.py.)"""
import sys, json
src = open('/root/work/num/gen/gen_pass.py').read()
src = src[:src.index("if __name__")]
def rep(a, b, n=1):
    global src
    assert src.count(a) == n, (a, src.count(a))
    src = src.replace(a, b)
rep("('hcC10','0 ≤ cC1'),", "('hφ0','φ = 0'),('hcC10','0 ≤ cC1'),")
rep("P('    : %s := by'%(('%s ≤ φ' if sign>0 else 'φ ≤ %s')%'PHIBOUND'))", "P('    : ROOTCONCL := by')")
rep("P('  have hpL : (-1 : ℝ) ≤ φ := (abs_le.mp hphi).1'); P('  have hpU : φ ≤ (1 : ℝ) := (abs_le.mp hphi).2')",
    "P('  have hpL : (0 : ℝ) ≤ φ := hφ0.ge'); P('  have hpU : φ ≤ (0 : ℝ) := hφ0.le')")
rep("pL,pU=Fr(-1),Fr(1); eLn=None", "pL,pU=Fr(0),Fr(0); eLn=None; excl=False")
rep("clear * - S hb1", "clear * - S hφ0 hb1")
rep("        ph=max(abs(pL),abs(pU)); pm=Fr(0) if pL*pU<=0 else min(abs(pL),abs(pU))",
    "        if pL>0 or pU<0:\n            excl=True; P(I+'exact absurd hφ0 (by linarith only [hpL, hpU])'); break\n        ph=max(abs(pL),abs(pU)); pm=Fr(0) if pL*pU<=0 else min(abs(pL),abs(pU))")
rep("""    bound=pL if sign>0 else pU
    P(I+('exact hpL' if sign>0 else 'exact hpU')); P('\\nend LatticeFracture')
    return '\\n'.join(L).replace('PHIBOUND',q(bound)),bound""",
"""    if excl:
        concl='False'; res=None
    else:
        G=max(abs(gL),abs(gU)); Dn=max(k1*(gU-gL),k1*gU-hL,hU-k1*gL,Fr(0))
        Fn=up(U['cF1']*G+U['cF2']*(gU-gL)); dcn=up(U['cC2']*Dn)
        P(I+'have hph : |φ| ≤ (0 : ℝ) := abs_le.mpr ⟨by linarith only [hpL, hpU], by linarith only [hpL, hpU]⟩')
        rest_box(I,'','','','',q(Dn),q(G),q(Fr(0)),q(Fn),q(dcn),N,'hph')
        P(I+'exact ⟨hrL, hrU, hgL, hgU, hhL, hhU, hR⟩')
        concl='%s ≤ rh ∧ rh ≤ %s ∧ WkL %s ∧ WkU %s ∧ WnL %s ∧ WnU %s ∧ Rest %s %s'%(q(rL),q(rU),q(gL),q(gU),q(hL),q(hU),q(Fn),q(dcn))
        res=dict(rL=str(rL),rU=str(rU),gL=str(gL),gU=str(gU),hL=str(hL),hU=str(hU),F=str(Fn),dc=str(dcn))
    P('\\nend LatticeFracture')
    return '\\n'.join(L).replace('ROOTCONCL',concl),res""")
exec(src)
if __name__ == '__main__':
    name = sys.argv[1]; B = load(sys.argv[2]); npass = int(sys.argv[3])
    txt, res = gen(name, B, 1, npass)
    open('/root/work/LatticeFracture/LatticeFracture/Analytic/%s.lean' % name, 'w').write(txt + '\n')
    json.dump(res, open('/root/work/num/gen/%s.json' % name, 'w'), indent=1)
    print('result', res)
