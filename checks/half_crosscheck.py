"""Second method, floating point, from the sines directly (no polynomials, no Bessel constants from the certificate)."""
import numpy as np
from math import pi
x=np.unique(np.concatenate([np.linspace(2e-3,pi-2e-3,40001),pi-np.geomspace(2e-3,.2,600),np.geomspace(1e-4,.2,600)])); L=np.sin(x)*(1+np.cos(x))
S=0*x; s=0*x; a=(9,); b=(9,); low=9
for n in range(1,3001):
    k=np.sin(n*x); S+=np.sin(k)/n; s+=k/n; q=S/L; i=q.argmin()
    if n==1: print("n=1 min ratio %.7f at x=%.4f (limit 1/2)"%(q[i],x[i])); continue
    a=min(a,(q[i],n,x[i])); r=s/L; j=r.argmin(); b=min(b,(r[j],n,x[j]))
    if n>=21: low=min(low,(s-((pi-x)/2-(1/np.sin(x/2)-.5)/(n+.5))).min())
print("n>=2 min S/L  %.6f n=%d x=%.4f  (need >0.5)"%a); print("n>=2 min s/L  %.6f n=%d x=%.4f  (need >=0.6)"%b); print("n>=21 min of s_n minus its claimed lower bound: %.2e (need >=0)"%low)
