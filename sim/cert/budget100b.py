from fractions import Fraction as F
import math
T1=F(41,10); T2=F(9,2); T3=F(625,100)  # T3^2=39.0625>=39
w=F(10122,10000)
c0a,c1a=F(623,1000),2*F(826,10000)
c0b,c1b=F(1205,1000),2*F(1958,10000)
def run(X,Xm,fa,fD,label):
    # mid
    ellM={2:F(7693,1000)}; lpM={3:2*F(23079,1000),5:2*F(23079,1000)*Xm}
    # far: |T|X<= (fa s+50.8)/k ; T envelope (fa t^2+50.8)(t^2+X)/t^6
    ellF={2:fa,4:fa*X+F(508,10),6:F(508,10)*X}
    c3=2*fa*X+2*F(508,10); c4=2*F(508,10)*X
    Bc={0:F(5222,1000)+fD+2*fa,1:F(7878,100),2:c3,4:c4}
    lpF={}
    for n,c in Bc.items():
        lpF[n+3]=lpF.get(n+3,0)+2*c
        lpF[n+5]=lpF.get(n+5,0)+2*c*X
    def polysq(p,a,b): return sum(p[i]*p[j]*(b**(i+j+1)-a**(i+j+1))/(i+j+1) for i in p for j in p)
    def invsq(c,a,b=None):
        return sum(c[i]*c[j]*(F(1)/a**(i+j-1)-(F(1)/b**(i+j-1) if b else 0))/(i+j-1) for i in c for j in c)
    def inv1(c,a,b=None): return sum(c[i]*(F(1)/a**(i-1)-(F(1)/b**(i-1) if b else 0))/(i-1) for i in c)
    def comb(e,l):
        g=dict(e)
        for n,c in l.items(): g[n-1]=g.get(n-1,0)+c
        return g
    sh=lambda e:{n-1:c for n,c in e.items()}
    A1=2*(T1*c0a+(T2-T1)*c0b+inv1(ellM,T2,T3)+inv1(ellF,T3))
    A2=2*(polysq({1:c1a},0,T1)+polysq({1:c1b},T1,T2)+invsq(lpM,T2,T3)+invsq(lpF,T3))
    B1=2*(polysq({1:c0a},0,T1)+polysq({1:c0b},T1,T2)+invsq(sh(ellM),T2,T3)+invsq(sh(ellF),T3))
    B2=2*(polysq({0:c0a,2:c1a},0,T1)+polysq({0:c0b,2:c1b},T1,T2)+invsq(comb(ellM,lpM),T2,T3)+invsq(comb(ellF,lpF),T3))
    wf=float(w)
    lam0=wf*float(A1)/(2*math.pi)
    N=math.sqrt(1.01*wf**2*float(B1)/(4*math.pi)); Q=math.sqrt(1.01*wf**2*float(B2)/(4*math.pi))
    print(label,"A1 %.3f A2 %.3f B1 %.2f B2 %.2f lam0 %.3f N %.3f Q %.3f total %.3f"%(A1,A2,B1,B2,lam0,N,Q,lam0+2*math.sqrt(N*Q)+0.002), "S=Q/N %.2f"%(Q/N))
    print("   lpF",{n:float(c) for n,c in sorted(lpF.items())}, "ellF",{n:float(c) for n,c in ellF.items()})
    return A1,A2,B1,B2
run(F(273,10),78,F(732,100),F(732,100),"old far consts")
run(F(273,10),78,F(5222,1000),F(467,100),"sharp far")
