import numpy as np
from design import ell
print("v kp | beta | lam0 | sqrt(2|m||m'|/pi) | total bound on x*tau | ratio to beta | tau bound")
for v in [0.5,0.6,0.75,0.9,0.98]:
    b=v*v
    for kp in [1.0,0.25,0.05]:
        t,l,x1,z1,B=ell(kp,b,L=800.,n=2**21)
        dt=t[1]-t[0]
        m=t*l; dm=np.gradient(m,t); dl=np.gradient(l,t)
        n2=np.sqrt((m*m).sum()*dt); d2=np.sqrt((dm*dm).sum()*dt)
        l1=np.abs(l).sum()*dt; dl2=np.sqrt((dl*dl).sum()*dt)
        lam0=l1/(2*np.pi)
        s=np.sqrt(2*n2*d2/np.pi)
        # tau bound: l1/(2 pi q)+dl2 sqrt(q/pi) minimized
        qs=np.logspace(-2,2,400); tb=(l1/(2*np.pi*qs)+dl2*np.sqrt(qs/np.pi)).min()
        print(f"{v} {kp} | {B:.3f} | {lam0:.4f} | {s:.4f} | {lam0+s:.4f} | {(lam0+s)/B:.3f} | {tb:.4f}   (|m|2={n2:.3f} |m'|2={d2:.3f} sup|l'|={np.abs(dl).max():.4f})",flush=True)
