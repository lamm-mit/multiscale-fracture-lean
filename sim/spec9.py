"""Closed forms of the window integrals (Lean: compV_cos, compV_integral, sin_cos_wave, cos_ibp4) against quadrature.
x = t - a in [0,1]; wave cos(th - xi x), th = psi + xi (psi = chi - xi (a + 1/2)).  usage: spec9.py w psi alpha beta"""
import numpy as np, sys
from scipy.optimize import brentq
w=float(sys.argv[1]); psi=float(sys.argv[2]); al=float(sys.argv[3]); be=float(sys.argv[4]); L=10.0; k=1.0
b=w*w; om=np.sqrt(k/b); xi=brentq(lambda z:2*k*(1-np.cos(z))-b*z*z,0.3,3.0); th=psi+xi
c0=lambda y:(1-y/L)**2*(al+be*y)
c1=lambda y:-(2/L)*(1-y/L)*(al+be*y)+be*(1-y/L)**2
c2=lambda y:2/L**2*(al+be*y)-4*be/L*(1-y/L)
c3=lambda y:6*be/L**2+0*y
P=lambda x:(b/k)*c0(x)-(b/k)**2*c2(x); P1=lambda x:(b/k)*c1(x)-(b/k)**2*c3(x)
v=lambda x:P(x)-P(0)*np.cos(om*x)-P1(0)*np.sin(om*x)/om
v1=lambda x:P1(x)+P(0)*om*np.sin(om*x)-P1(0)*np.cos(om*x)
G=lambda f,f1,x:f1(x)*np.cos(th-xi*x)-xi*f(x)*np.sin(th-xi*x)
x=np.linspace(0,1,200001); q=lambda f:np.trapezoid(f,x)
# closed forms
Ipsi=(xi**2*(G(c0,c1,1)-G(c0,c1,0))-(G(c2,c3,1)-G(c2,c3,0)))/xi**4
Cv=(Ipsi-(G(v,v1,1)-G(v,v1,0)))/(om**2-xi**2)
ipsi0=(al*(1-1/L+1/(3*L*L))+be*(0.5-2/(3*L)+1/(4*L*L)))
Mv=(ipsi0-(v1(1)-v1(0)))/om**2
s=lambda x:np.sin(om*x); s1=lambda x:om*np.cos(om*x)
Cs=(G(s,s1,1)-G(s,s1,0))/(xi**2-om**2); Ms=(1-np.cos(om))/om
print('Ipsi %.8f quad %.8f'%(Ipsi,q(c0(x)*np.cos(th-xi*x))))
print('Cv   %.8f quad %.8f'%(Cv,q(v(x)*np.cos(th-xi*x))))
print('Mv   %.8f quad %.8f'%(Mv,q(v(x))))
print('Cs   %.8f quad %.8f'%(Cs,q(s(x)*np.cos(th-xi*x))))
print('Ms   %.8f quad %.8f'%(Ms,q(s(x))))
print('v(1) %.6f v1(1) %.6f  meanE(K=v) = 1 - rho*Cv/Mv, Cv/Mv = %.6f ; Cs/Ms = %.6f'%(v(1),v1(1),Cv/Mv,Cs/Ms))
