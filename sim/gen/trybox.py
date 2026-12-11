"""Float check: pass of the bound system with the proved boxes of a piece.
usage: trybox.py floatbox.json coef.json rest.json sign npass [key=factor ...] [key:=value ...]"""
import json, sys, os, subprocess
fb, cf, rs, sign, npass = sys.argv[1:6]
B = json.load(open(fb)); C = json.load(open(cf)); R = json.load(open(rs))
def iv(e): return [e[0]-e[1], e[0]+e[1]]
B['Ah']=iv(C['eAh']); B['Ch']=iv(C['eCh']); B['Gm']=iv(C['eGm']); B['Ev']=iv(C['eEv']); B['Mv']=iv(C['eMv'])
B['rv']=B['rv']*B['Mv'][1]
for n in ('sm','smu','am','amu'): B[n]=R[n]
for a in sys.argv[6:]:
    if ':=' in a:
        n,v=a.split(':='); B[n]=json.loads(v)
    else:
        n,f=a.split('='); f=float(f)
        B[n]=[x*f for x in B[n]] if isinstance(B[n],list) else B[n]*f
json.dump(B,open('/tmp/trybox.json','w'))
out=subprocess.run([sys.executable,'gen_pass.py','TmpTest','/tmp/trybox.json',sign,npass],capture_output=True,text=True)
print(out.stdout.strip().split('\n')[-1], out.stderr[-300:])
os.remove('/root/work/LatticeFracture/LatticeFracture/Analytic/TmpTest.lean')
