# Whole data pipeline for a new box of periods: roots of the strain at three periods, node
# vectors, contraction tables with checkpoints, literal bounds, Lean files, fast pre-check.
# usage: boxall.py NAME K   (box centre Tc0 + 6 sigma K)
import sys, os, re, json, math, subprocess
from fractions import Fraction as F
sys.path.insert(0, '/root/work/num/range')
import boxgen
from boxgen import export, strain, G, OUTROOT
from fixpt import solve
JS = '/root/work/num/range/boxes.json'
LEAN = '/root/work/LatticeFracture'
ENV = dict(os.environ, PATH='/root/.elan/bin:' + os.environ['PATH'])
TC0 = 1070527989757; SIGMA = 1338000; DELTA = 500000
TAU0 = 934598525600; C0S = -15.0773; CURV = 346.7
def lean(fn):
    out = subprocess.run(['lake', 'env', 'lean', fn], cwd=LEAN, env=ENV, capture_output=True, text=True)
    return out.stdout + out.stderr
def root(T, guess, tag):
    t = guess
    for it in range(3):
        export(t, T - t, tag)
        _, ps, X = solve(tag, verbose=False)
        f = float(strain(tag, X, ps))
        print('  root iter', it, t, '%.3e' % f, flush=True)
        if abs(f) < 2e-11: break
        t = t - round(f / 0.1737 * G)
    return t
def qlit(x, dig, up=True):
    n = math.ceil(x * 10**dig) if up else math.floor(x * 10**dig)
    return f'{n} / 10 ^ {dig}'
def sub(src, box):
    return src.replace('B0', box)
def main(box, k):
    D = json.load(open(JS))
    Tc = TC0 + 6 * SIGMA * k
    if box not in D['BOX']:
        r = {}
        for u in (-3, 0, 3):
            dT = (Tc + SIGMA * u - TC0) / G
            g = TAU0 + round((C0S * dT + CURV / 2 * dT * dT) * G)
            r[u] = root(Tc + SIGMA * u, g, f'{box}r')
        kq = round((r[3] - r[-3]) / 6)
        D['BOX'][box] = dict(Tc=Tc, tstar=r[0], sigma=SIGMA, kq=kq, delta=DELTA)
        json.dump(D, open(JS, 'w'), indent=1)
        print('box', D['BOX'][box], 'roots', r, flush=True)
    boxgen.BOX = D['BOX']
    b = D['BOX'][box]; kp = b['sigma'] - b['kq']
    tm = b['tstar'] - b['delta']; t21 = b['Tc'] - tm
    os.makedirs(OUTROOT + box, exist_ok=True)
    nd = boxgen.nodes(box)
    for name, a1, a2 in nd:
        tag = f'{box}{name}'
        export(a1, a2, tag)
        info = boxgen.writevec(box, name, tag, a1, a2)
        json.dump(info, open(f'/tmp/rk/info_{tag}.json', 'w'))
    # contraction tables
    for fn in ('GenL', 'GenL4'):
        s = open(f'/tmp/rk/{fn}_B0.lean').read()
        s = sub(s, box).replace('a1 := 934598025600', f'a1 := {tm}').replace('a2 := 135929964157', f'a2 := {t21}')
        s = s.replace('phase durations 934598025600 / 10^12 and 135929964157 / 10^12', f'phase durations {tm} / 10^12 and {t21} / 10^12')
        open(f'/tmp/rk/{fn}_{box}.lean', 'w').write(s)
        out = lean(f'/tmp/rk/{fn}_{box}.lean'); print(out.strip()[-400:], flush=True)
        if fn == 'GenL':
            subprocess.run(['lake', 'build', f'LatticeFracture.Range.{box}.LData'], cwd=LEAN, env=ENV, capture_output=True)
        if fn == 'GenL4':
            nb5 = int(re.search(r'nb5 (\d+)e-9', out).group(1)) / 1e9
            nb6 = int(re.search(r'nb6 (\d+)e-9', out).group(1)) / 1e9
            assert 'n5 ok true' in out and 'nrmOK true' in out
    # statistics of the nodes and of the lower stage
    imp = ''.join(f'import LatticeFracture.Range.{box}.V{n}\n' for n, _, _ in nd)
    nsl = ', '.join(f'("{n}", ⟨par {a1} {a2}, V{n}⟩)' for n, a1, a2 in nd)
    st = f'''import LatticeFracture.Range.BoxLine
import LatticeFracture.Range.{box}.LData
{imp}open LatticeFracture.Cert LatticeFracture.Range LatticeFracture.Range.{box}
def par (a1 a2 : ℕ) : RPar :=
  {{ B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }}
def ns : List (String × RPCert) := [{nsl}]
def fmt (q : ℚ) (s : ℕ) : String := toString (q * 10 ^ s).ceil ++ "e-" ++ toString s
def Q : RCPar := {{ toRPar := par {tm} {t21}, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := {box}.L0, e1 := {box}.e0 }}
def main : IO Unit := do
  for (nm, n) in ns do
    IO.println s!"NODE {{nm}} ok {{n.ok}} xn {{fmt n.xn 12}} res {{fmt n.res 22}} e {{fmt ((n.P.E1.T.nrmF : ℚ) / n.P.S + n.P.E1.err) 12}} sv {{fmt (n.sv - 1) 20}} e1xn {{fmt (8 / 3 * (n.P.E1.err * n.xn)) 20}}"
  IO.println s!"okA {{Q.okA}}"
  for k in List.range 5 do
    IO.println s!"LEV {{k}} okN {{Q.okN k}} nb {{fmt (Q.nb k) 9}}"
#eval main
'''
    open(f'/tmp/rk/Stat{box}.lean', 'w').write(st)
    subprocess.run(['lake', 'build'] + [f'LatticeFracture.Range.{box}.V{n}' for n, _, _ in nd] + [f'LatticeFracture.Range.{box}.LData', f'LatticeFracture.Range.{box}.L4Data', f'LatticeFracture.Range.{box}.L5Data'], cwd=LEAN, env=ENV, capture_output=True)
    out = lean(f'/tmp/rk/Stat{box}.lean'); print(out.strip()[-1500:], flush=True)
    assert 'false' not in out and 'error' not in out
    N = {}
    for m in re.finditer(r'NODE (\w+) ok true xn (-?\d+)e-12 res (-?\d+)e-22 e (-?\d+)e-12 sv (-?\d+)e-20 e1xn (-?\d+)e-20', out):
        N[m.group(1)] = dict(xn=int(m.group(2)) / 1e12, res=int(m.group(3)) / 1e22, e=int(m.group(4)) / 1e12, sv=int(m.group(5)) / 1e20, e1=int(m.group(6)) / 1e20)
    assert len(N) == 8 and all(v['xn'] == 1.0 for v in N.values())
    nb = [int(m.group(1)) + 1 for m in re.finditer(r'LEV \d okN true nb (\d+)e-9', out)]
    assert len(nb) == 5
    def mline(ln):
        sv = [N[f'{ln}{i}']['sv'] for i in range(4)]
        mid = round((max(sv) + min(sv)) / 2 * 1e12)
        dev = max(abs(v - mid / 1e12) for v in sv) + max(N[f'{ln}{i}']['e1'] for i in range(4))
        m = f'1 - {-mid} / 10 ^ 12' if mid < 0 else f'1 + {mid} / 10 ^ 12'
        return m, qlit(dev * 1.03 + 2e-12, 12)
    mm, bsm = mline('m'); mp, bsp = mline('p')
    bq = [f'{x} / 10 ^ 9' for x in nb] + [qlit(nb5 + 2e-7, 6), qlit(nb6 + 2e-7, 6)]
    bf = [x / 1e9 for x in nb] + [math.ceil((nb5 + 2e-7) * 1e6) / 1e6, math.ceil((nb6 + 2e-7) * 1e6) / 1e6]
    prod = 1.0
    for x in bf[:6]: prod *= 1 + x
    C0 = math.ceil(prod / (1 - bf[6]) + 0.01)
    be = math.ceil(max(v['e'] for v in N.values()) * 1e5 + 0.5) / 1e5
    fl = lambda t: (1 + t * 4.37 / 64 + (t * 4.37 / 64) ** 2) ** 64
    tmax = (tm + 3 * abs(b['kq'])) / G
    th = min((i / 1000 for i in range(550, 680)), key=lambda t: max(fl(t), fl(tmax - t) * be))
    nu1 = math.ceil(max(fl(th), fl(tmax - th) * be) * 100 + 1) / 100
    bmax = (b['Tc'] - tm + 3 * abs(kp) + abs(b['kq'])) / G
    L = dict(bx='1', br=qlit(max(v['res'] for v in N.values()) * 1.02, 17), be=qlit(be, 5),
             mm=mm, bsm=bsm, mp=mp, bsp=bsp, c1='11 / 10 ^ 6', c2='1 / 10 ^ 10', c3='1 / 10 ^ 14',
             b=bq, C0=str(C0), theta=f'{round(th * 1000)} / 1000', nu1=qlit(nu1, 2), nu2=qlit(fl(bmax) + 5e-4, 3),
             mu='36 / 10 ^ 5')
    D['LIT'][box] = L
    json.dump(D, open(JS, 'w'), indent=1)
    import boxdefs, boxcerts
    boxdefs.LIT = D['LIT']; boxdefs.BOX = D['BOX']
    def check(full):
        boxdefs.defs(box)
        r = subprocess.run(['lake', 'build', f'LatticeFracture.Range.{box}.Defs'], cwd=LEAN, env=ENV, capture_output=True, text=True)
        assert 'error' not in r.stdout, r.stdout[-800:]
        s = sub(open('/tmp/rk/ChkB0.lean').read(), box)
        if full:
            s += '''def main2 : IO Unit := do
  let c := Bx
  for n in [c.Lm.n0, c.Lm.n1, c.Lm.n2, c.Lm.n3] do
    IO.println s!"sign {(signCert n c.sa c.sb).okG (tighten c.μ rchecks) 249}"
  for L in [Lm, Lp] do
    for n in [L.n0, L.n1, L.n2, L.n3] do
      IO.println s!"node {LCert.nodeOK n L.m L.bx L.br L.be L.bs}"
  IO.println s!"QLo {RCPar.okLo Q Qb L4 e4} QS {okS Q.SC L4 e4 L5 e5 (Qb.getD 5 0)} QTop {okTop Q.SC L5 e5 (Qb.getD 6 0)}"
#eval main2
'''
        open(f'/tmp/rk/Chk{box}.lean', 'w').write(s)
        return lean(f'/tmp/rk/Chk{box}.lean')
    out = check(False)
    c = re.findall(r'c1 (\d+)e-16 c2 (\d+)e-16 c3 (\d+)e-18', out)
    c1 = max(int(x[0]) for x in c) / 1e16; c2 = max(int(x[1]) for x in c) / 1e16; c3 = max(int(x[2]) for x in c) / 1e18
    L['c1'] = qlit(c1 * 1.0005, 9); L['c2'] = qlit(c2 * 1.01, 13); L['c3'] = qlit(c3 * 1.05, 17)
    json.dump(D, open(JS, 'w'), indent=1)
    out = check(True); print(out.strip()[-1800:], flush=True)
    ok = 'okB true' in out and out.count('sign true') == 4 and out.count('node true') == 8 and 'QLo true QS true QTop true' in out and 'false' not in out
    print(box, 'PRECHECK', 'PASS' if ok else 'FAIL', flush=True)
    boxcerts.certs(box)
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]))
