"""Sizes in affConv_le / affFree_le: largest slope of the normalized harmonic crack, class constant."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75; kp=0.1
for w in map(float,sys.argv[1:]):
    b=w*w
    s=fp.solve(-28.0,w=w,nsub=40); eta,U,V=s['eta'],s['U'],s['V']
    m=(eta>=0)&(eta<=60); I0=np.trapezoid(U[m],eta[m])
    H=U/I0; H1=-V/w/I0
    xi1=brentq(lambda x:2*(1-np.cos(x))-b*x*x,0.3,3.0)
    zeta1=brentq(lambda x:2*(1-np.cos(x))-b*x*x+kp,0.3,3.0)
    beta=brentq(lambda x:2*(np.cosh(x)-1)-b*x*x-kp,0.05,3.0)
    mm=(eta>-20)&(eta<40)
    h_all=abs(H1[mm]).max(); h_ahead=abs(H1[(eta>=0)&(eta<40)]).max()
    B=0.158
    for a,phi,E in [(-2.2 if w<0.96 else -3.0,0.0,0.15),(-2.5 if w<0.96 else -3.3,0.05,0.15),(-2.0,0.05,0.15)]:
        N3=np.exp(3*(a+1))*(kap*abs(phi)*(1+np.exp(-3))+kap*2*E*np.exp(-3)/3+kap*E/3)
        C3=N3*(1+(1+xi1**2)/8)*np.exp(B)/6/0.432
        conv=4/3*((C3+abs(zeta1-1j)*C3/3)/3)/3*h_all*np.exp(B)
        c=0.29
        print('w %.2f xi1 %.3f zeta1 %.3f beta %.3f H(0) %.4f slope-line %.4f h_all %.3f h_ahead %.3f | a %.1f phi %.2f: N3 %.2e C3 %.2e conv bound %.2e (in units of U: same, H normalized int=1; c=U(0)/H(0)=%.3f)'%(w,xi1,zeta1,beta,np.interp(0,eta,H),kp/(1-b),h_all,h_ahead,a,phi,N3,C3,conv,np.interp(0,eta,fp.solve(a,w=w,nsub=40)['U'])/np.interp(0,eta,H)))
