from fractions import Fraction as F
T=F(9,2)
def D(x): return F(str(x))
def l1(M,c):  # 2*(T*M + sum c_j/((j+1) T^(j+1)))
    return 2*(T*D(M)+sum(D(cj)/((j+1)*T**(j+1)) for j,cj in enumerate(c)))
def l2(p,c):
    a=sum(D(p[i])*D(p[j])*T**(i+j+1)/(i+j+1) for i in range(len(p)) for j in range(len(p)))
    b=sum(D(c[i])*D(c[j])/((i+j+1)*T**(i+j+1)) for i in range(len(c)) for j in range(len(c)))
    return 2*(a+b)
A1=l1(1.185,[7.693,0,260.0496,0,1381.76])
A2=l2([0,0.3824],[0,0,54.364,157.56,3554.166,4285.632,32716.5952,0,150335.488])
B1=l2([0,1.185],[7.693,0,260.0496,0,1381.76])
B2=l2([1.185,0,0.3824],[0, 62.057, 157.56, 3814.2156, 4285.632, 34098.3552, 0, 150335.488])
for n,v in [("A1",A1),("A2",A2),("B1",B1),("B2",B2)]: print(n,float(v))
import math
w=1.006
print("lam0",w*float(A1)/(2*3.14), "A2q",math.sqrt(w*w*float(A2)/(2*3.14)))
print("N",math.sqrt((1.01*w*w*float(B1)+101*7.32**2*8/3e6)/(4*3.14)),"Q",math.sqrt((1.01*w*w*float(B2)+1e-9)/(4*3.14)))
