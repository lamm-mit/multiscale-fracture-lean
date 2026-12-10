from fractions import Fraction as F
import math
T1=F(41,10); T=F(9,2)
w=F(10122,10000)
c0a,c1a=F(623,1000),2*F(826,10000)      # N1: |l|<=w c0a, |l'|<=w c1a t
c0b,c1b=F(1205,1000),2*F(1958,10000)
X=F(273,10)
# tail l: (7.693 t^2+50.8)(t^2+X)/t^6
ell={2:F(7693,1000),4:F(7693,1000)*X+F(508,10),6:F(508,10)*X}
# far T1 envelope: B=(27.182+78.78/t+c3/t^2+c4/t^4), |T'|2t <= B (t^2+X) 2t/t^6
c3=2*F(732,100)*X+2*F(508,10); c4=2*F(508,10)*X
Bc={0:F(27182,1000),1:F(7878,100),2:c3,4:c4}
lp={}
for n,c in Bc.items():
    lp[n+3]=lp.get(n+3,0)+2*c
    lp[n+5]=lp.get(n+5,0)+2*c*X
def polysq(p,a,b):  # p dict power->coef ; int_a^b (sum)^2
    return sum(p[i]*p[j]*(b**(i+j+1)-a**(i+j+1))/(i+j+1) for i in p for j in p)
def tailsq(c,T): return sum(c[i]*c[j]/((i+j-1)*T**(i+j-1)) for i in c for j in c)
def tail1(c,T): return sum(c[i]/((i-1)*T**(i-1)) for i in c)
A1=2*(T1*c0a+(T-T1)*c0b+tail1(ell,T))
A2=2*(polysq({1:c1a},0,T1)+polysq({1:c1b},T1,T)+tailsq(lp,T))
B1=2*(polysq({1:c0a},0,T1)+polysq({1:c0b},T1,T)+tailsq({n-1:c for n,c in ell.items()},T))
g=dict(ell)
for n,c in lp.items(): g[n-1]=g.get(n-1,0)+c
B2=2*(polysq({0:c0a,2:c1a},0,T1)+polysq({0:c0b,2:c1b},T1,T)+tailsq(g,T))
print("ell",{n:float(c) for n,c in ell.items()}); print("lp",{n:float(c) for n,c in sorted(lp.items())}); print("g",{n:float(c) for n,c in sorted(g.items())})
print("A1 %.4f A2 %.4f B1 %.4f B2 %.4f"%(A1,A2,B1,B2))
wf=float(w)
lam0=wf*float(A1)/(2*math.pi)
N=math.sqrt(1.01*wf**2*float(B1)/(4*math.pi)); Q=math.sqrt(1.01*wf**2*float(B2)/(4*math.pi))
print("lam0 %.4f N %.4f Q %.4f  2sqrt(NQ) %.4f total %.4f"%(lam0,N,Q,2*math.sqrt(N*Q),lam0+2*math.sqrt(N*Q)+0.002))
for S in [1.5,1.75,2,2.25]:
    print(S, lam0+0.002+math.sqrt(S)*N+Q/math.sqrt(S))
print("lap bound: lam0 + sqrt(A2)-type:", wf*math.sqrt(float(A2)/(2*math.pi)))
print("need C <=",15/16*math.sqrt(100/0.785), 15/16*math.sqrt(100/0.925))
