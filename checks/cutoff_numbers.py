# every number quoted in the paper's nested-sine section, recomputed independently
import mpmath as mp, numpy as np
mp.mp.dps=30
def nest(s,j):
    for _ in range(j): s=mp.sin(s)
    return s
def G(r):
    f=lambda s:nest(s,r-1); p=mp.pi
    I=mp.quad(lambda w:(f(mp.sin(w))+f(mp.sin(p/3-w))-f(mp.sin(p/3+w)))/w,[0,p/12,p/6,p/4,p/3])
    return p/(3*mp.sqrt(3))*f(mp.sqrt(3)/2)-I/3
print("G",{r:mp.nstr(G(r),8) for r in (1,2,35,36,37,38)})
x=839*mp.pi/1260
for r in (36,37,38): print("sum r=%d n=420 x=839pi/1260:"%r,mp.nstr(mp.fsum(nest(k*x,r)/k for k in range(1,421)),12))
print("x in degrees",mp.nstr(mp.degrees(x),10))
# first n that fails at r=37
K=np.arange(1,3001); best=None
xs=2*np.pi/3-np.linspace(.5,1.6,1500)[:,None]/K[None,:]*1.0
first=None
g=np.concatenate([np.linspace(.0005,.02,1600)]); X=2*np.pi/3-g; S=np.zeros_like(X)
for n in range(1,1200):
    f=n*X
    for _ in range(37): f=np.sin(f)
    S+=f/n
    if S.min()<0: first=(n,X[S.argmin()],S.min()); break
print("smallest n with a negative value on a fine grid left of 2pi/3 (r=37):",first)
# Fourier coefficients b_m for r=36 : positivity and tail
th=np.arange(4096)*2*np.pi/4096; F=th.copy()
for _ in range(36): F=np.sin(F)
b=2*np.imag(-np.fft.fft(F))/4096*1.0
b=b[1:140:2]; print("b_1..b_9",b[:5],"min b_m m<=69",b[:35].min(),"sum beyond 69",abs(b[35:]).sum())
