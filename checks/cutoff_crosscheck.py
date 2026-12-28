# independent numerical check of the theorem: direct nested sines only, no waves, no shared code
import numpy as np
rng=np.random.default_rng(11); worst={}
x=np.concatenate([np.linspace(1e-3,np.pi-1e-3,500),2*np.pi/3-np.geomspace(1e-4,.06,200),np.pi-np.geomspace(1e-3,.4,80)])
lo=np.full(40,9.0); S=np.zeros((40,len(x)))
for k in range(1,2501):
    f=k*x
    for r in range(1,41):
        f=np.sin(f); S[r-1]+=f/k
    if k>=2: lo=np.minimum(lo,(S/np.minimum(1,np.minimum(x,(np.pi-x)**3))).min(1))
print("scaled minimum over n=2..2500, by depth:",{r:float("%.3g"%lo[r-1]) for r in (1,10,30,34,35,36,37,38,40)})
