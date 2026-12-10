# best quadratic minorant k(A + B x^2) <= |hC(x - i y)| uniformly for 0.81 <= b <= 0.98 (k = 1); coefficient = (1/(2 sqrt(AB))) (1-e^{-y})/y
import numpy as np
x=np.linspace(0,60,60001)
for y in [3.0,3.25,3.5,3.75,4.0]:
    m=np.full_like(x,1e9)
    for b in np.linspace(0.81,0.98,35):
        xi=x-1j*y; m=np.minimum(m,abs(2*(1-np.cos(xi))-b*xi*xi))
    best=(0,0,0)
    for B in np.linspace(0.02,0.8,157):
        A=np.min(m-B*x*x)
        if A>0 and A*B>best[0]: best=(A*B,A,B)
    AB,A,B=best
    I1=1/(2*np.sqrt(AB)); true=np.trapezoid(1/m,x)/np.pi
    print('y %.2f best A %.2f B %.3f  I1 bound %.4f (inf-envelope integral %.4f)  box coeff %.4f (env %.4f)  min|hC| %.2f at x %.2f'%(y,A,B,I1,true,I1*(1-np.exp(-y))/y,true*(1-np.exp(-y))/y,m.min(),x[m.argmin()]))
