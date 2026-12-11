from fractions import Fraction as F
import math
L=F(1047,10000)
zones=[(F(23,10),F(557,10000),F(369,100000)),(F(16,5),F(725,10000),F(59,10000)),(F(41,10),F(961,10000),F(986,100000)),(F(9,2),F(1173,10000),F(1426,100000))]
near=[]
for T,c0,c1 in zones:
    near.append((T,L*c0,L*2*c1))
    print("zone t<=",float(T),"ell<=",float(L*c0),"ell1<=",float(L*2*c1),"t")
# tail: ell <= sum a_i/t^i ; ell1 <= sum b_i / t^i
a={2:L*F(14493,10000),4:L*F(14493,10000)*F(68,10)}
P=F(14493,10000)
# 2*[(P+6.068/t)+2P(1+6.8/t^2)]*(1/t^3+6.8/t^5)
inner={0:3*P,1:F(6068,1000),2:2*P*F(68,10)}
b={}
for i,v in inner.items():
    for j,w in ((3,F(1)),(5,F(68,10))):
        b[i+j]=b.get(i+j,0)+2*v*w*L
print("tail ell:",{i:float(v) for i,v in a.items()},a)
print("tail ell1:",{i:float(v) for i,v in sorted(b.items())},sorted(b.items()))
def intpow(c,n,a_,b_): return c*(b_**(n+1)-a_**(n+1))/(n+1)
def far(c,n,T): return c/((n-1)*T**(n-1))
T4=F(9,2)
# A1
A1=0;A2=0;B1=0;B2=0;prev=F(0)
for T,e0,e1 in near:
    A1+=intpow(e0,0,prev,T); A2+=intpow(e1*e1,2,prev,T); B1+=intpow(e0*e0,2,prev,T)
    # (e0 + e1 t^2)^2
    B2+=intpow(e0*e0,0,prev,T)+intpow(2*e0*e1,2,prev,T)+intpow(e1*e1,4,prev,T)
    prev=T
for i,v in a.items(): A1+=far(v,i,T4)
for i,v in b.items():
    for j,w in b.items(): A2+=far(v*w,i+j,T4)
for i,v in a.items():
    for j,w in a.items(): B1+=far(v*w,i+j-2,T4)
c={}
for i,v in a.items(): c[i]=c.get(i,0)+v
for i,v in b.items(): c[i-1]=c.get(i-1,0)+v
for i,v in c.items():
    for j,w in c.items(): B2+=far(v*w,i+j,T4)
A1*=2;A2*=2;B1*=2;B2*=2
print("A1",float(A1),"A2",float(A2),"B1",float(B1),"B2",float(B2))
Pn=float(A1)/6.28; Q=math.sqrt(float(A2)/6.28)
best=min((S*Pn+Q/math.sqrt(S),S) for S in [x/100 for x in range(1,400)])
print("P",Pn,"Q",Q,"lap bound",best)
