from fractions import Fraction as F
T=F(9,2)
def D(s): return F(s)
def near(p):
    return sum(p[i]*p[j]*T**(i+j+1)/(i+j+1) for i in range(len(p)) for j in range(len(p)))
def tail(c):
    return sum(c[i]*c[j]/((i+j+1)*T**(i+j+1)) for i in range(len(c)) for j in range(len(c)))
cA1=[D('7.7'),0,D('639.85'),0,D('3886.2')]
A1=2*(T*D('1.185')+sum(c/((j+1)*T**(j+1)) for j,c in enumerate(cA1)))
print('A1',float(A1))
pA2=[0,D('0.3824')]; cA2=[0,0,D('60.826'),342,D('7212.589'),26163,D('211338.9'),0,D('1189177.2')]
print('A2',float(2*(near(pA2)+tail(cA2))))
pB1=[0,D('1.185')]; cB1=[D('7.7'),0,D('639.85'),0,D('3886.2')]
print('B1',float(2*(near(pB1)+tail(cB1))))
pB2=[D('1.185'),0,D('0.3824')]; cB2=[0,D('68.526'),342,D('7852.439'),26163,D('215225.1'),0,D('1189177.2')]
print('B2',float(2*(near(pB2)+tail(cB2))))
