import numpy as np, cmath
k=1.0
def beta(kp,b):
    lo,hi=1e-9,50.
    f=lambda B: 2*k*(np.cosh(B)-1)-b*B*B-kp
    for _ in range(200):
        m=(lo+hi)/2
        if f(m)>0: hi=m
        else: lo=m
    return lo
def czeros(kp,b):
    # complex zeros of g(z)=kp+2k(1-cos z)-b z^2 in upper half plane, Re>0, by Newton from a grid
    g=lambda z: kp+2*k*(1-cmath.cos(z))-b*z*z
    dg=lambda z: 2*k*cmath.sin(z)-2*b*z
    found=[]
    for re in np.linspace(0.3,14,56):
        for im in np.linspace(0.2,6,30):
            z=complex(re,im)
            try:
                for _ in range(60):
                    z=z-g(z)/dg(z)
            except Exception: continue
            if abs(g(z))<1e-9 and z.imag>1e-6 and z.real>1e-6 and z.real<14:
                if not any(abs(z-w)<1e-6 for w in found): found.append(z)
    return sorted(found,key=lambda z:z.imag)
if __name__=="__main__":
 for b in [0.25,0.3,0.4,0.5,0.7,0.9,0.99]:
  for kp in [0.1,0.5,1.0,3.0,10.0]:
   B=beta(kp,b); cz=czeros(kp,b)
   print(f"b={b} kp={kp} beta={B:.3f} lowest complex zeros: "+", ".join(f"{z.real:.2f}+{z.imag:.2f}i" for z in cz[:2]))
