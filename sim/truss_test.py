"""Truss comparison test: strain slope behind the switch, harmonic strain one spacing ahead, spectral radius."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75
def sol(etas,w):
    s=fp.solve(etas,w=w,nsub=40); return s['eta'],s['U'],s['e_switch']
def run(w):
    b=w*w
    eta,UH,_=sol(-28.0,w); H=lambda q: np.interp(q,eta,UH)/np.interp(0.0,eta,UH)
    phi=lambda e: sol(e,w)[2]-1
    ets=np.arange(-4.5,-0.9,0.1); ph=[phi(e) for e in ets]
    root=None
    for i in range(len(ets)-1,0,-1):
        if ph[i-1]>0 and ph[i]<0: root=brentq(phi,ets[i-1],ets[i],xtol=1e-8); break
    eta,U,es=sol(root,w); Uf=lambda q: np.interp(q,eta,U); r=Uf(0.0)
    q=np.linspace(root-8,root+2,4001); e=Uf(q+1)-Uf(q); de=np.gradient(e,q)
    m_b=q<=root
    print('w %.3f crack %.4f r %.4f  eps %.5f'%(w,root,-r,Uf(-21)-Uf(-22)))
    print('  max e\' on (-inf,etas+2]: %.2e ; max e\' behind switch %.2e ; min e behind %.5f ; max e behind %.5f'%(de.max(),de[m_b].max(),e[m_b].min(),e[m_b].max()))
    print('  max e\' on [etas+1,etas+2] %.4f  (interval [%.2f,%.2f])'%(de[q>=root+1].max(),root+1,root+2))
    # harmonic strain and crest
    qq=np.linspace(-9,-0.5,3401); eH=(H(qq+1)-H(qq)); rs=r  # r* = crack r
    i=np.argmax(np.where(qq<root,rs*eH,-9)); crest=qq[i]
    # first crest behind crack
    cand=[j for j in range(1,len(qq)-1) if qq[j]<root and eH[j]*rs>=eH[j-1]*rs and eH[j]*rs>=eH[j+1]*rs]
    crest=qq[cand[-1]]; print('  crest of r*eH at %.3f value-1 = %.4f'%(crest,rs*eH[cand[-1]]-1))
    for ea in [crest-1.0,crest-0.8,crest-1.2]:
        eta2,U2,es2=sol(ea,w); U2f=lambda x: np.interp(x,eta2,U2); r2=U2f(0.0)
        x=np.linspace(ea-6,ea+2,3201); e2=U2f(x+1)-U2f(x); d2=np.gradient(e2,x)
        print('  etas_a %.3f: phi %.4f  r %.4f  e(etas+1)-1 %.4f  r*eH(etas+1)-1 %.4f  max e\' on [etas+1,etas+2] %.4f  max e\' on (-inf,etas+1] %.4f'%(ea,es2-1,-r2,e2[np.argmin(abs(x-ea-1))]-1,rs*(H(ea+2)-H(ea+1))-1,d2[x>=ea+1].max(),d2[x<=ea+1].max()))
    # spectral radius of K_in on (-L, etas+1]: weights k/b on window, k1/b behind
    n=40; L=12; x=np.arange(-L,1,1.0/n)+0.5/n; dx=1.0/n
    D=np.abs(x[:,None]-x[None,:]); T=np.clip(1-D,0,None)*dx
    wgt=np.where(x>=0,1.0,fp.K1)/b
    K=T*wgt[None,:]
    print('  spectral radius of K_in %.4f'%np.abs(np.linalg.eigvals(K)).max())
for w in map(float,sys.argv[1:]): run(w)
