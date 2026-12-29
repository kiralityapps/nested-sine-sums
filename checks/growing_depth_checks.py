"""Tests the inequalities and constants stated in paper/growing-depth.tex in floating point. Not part of the proof."""
import numpy as np, math
from mpmath import mp, mpf, iv, quad, inf
pi=math.pi; ok=True
def T(name,c):
    global ok; ok&=bool(c); print("ok " if c else "BAD",name)
def sg(k,z):
    z=np.array(z,float)
    for _ in range(k): z=np.sin(z)
    return z
q=lambda v:1/np.sin(v)**2-1/v**2
v=np.linspace(1e-2,1,4000); T("(2) q>=1/3 on (0,1]",(q(v)>=1/3).all())
v=np.linspace(1e-2,.9,4000); T("(2) q<=.43 on (0,.9]",(q(v)<=.43).all()); T("(2) q rises",(np.diff(q(v))>-1e-10).all())
v=np.linspace(1e-2,1.2,4000); T("(2) q<=.51 on (0,1.2]",(q(v)<=.51).all()); print("   q(.9),q(1.2)",q(.9),q(1.2))
v=np.linspace(1e-2,3.1,3000);d=1e-5
T("q' formula",np.allclose((q(v[50:]+d)-q(v[50:]-d))/(2*d),2*(np.sin(v[50:])**3-v[50:]**3*np.cos(v[50:]))/(v[50:]**3*np.sin(v[50:])**3),rtol=1e-3,atol=1e-3))
v=np.linspace(0,.9,2000); T("sin^3 chain",((v-v**3/6)**3+1e-15>=v**3*(1-v**2/2+v**4/24)).all())
z=np.linspace(1e-3,pi-1e-3,2001)
T("(1)",all(np.allclose(1/sg(k,z)**2,1/z**2+sum(q(sg(j,z)) for j in range(k)),rtol=1e-6) for k in(1,2,5,20)))
T("L1a",all((abs(sg(k,z))<=math.sqrt(3/(k+2))+1e-12).all() for k in range(1,200)))
h=np.linspace(0,pi/2,1500)
T("L1b mono",all((np.diff(sg(k,h))>=-1e-14).all() and (np.diff(sg(k,h+pi/2))<=1e-14).all() for k in range(1,60)))
T("L1b rise",all((np.diff(sg(k,h))<=np.diff(sg(p,h))+1e-14).all() for p in range(1,30) for k in range(p,60,3)))
T("L1c",all((np.diff(sg(k,z)/z)<=1e-12).all() for k in range(1,60)))
w=np.linspace(.01,.9,600); T("L1d",all((np.diff(1/sg(k,w)**2-1/w**2)>=-1e-9).all() for k in range(1,60)))
rng=np.random.default_rng(1)
def terms(x,n): return np.array([sg(k,k*x)/k for k in range(1,n+1)])
b2=True;b3=True;b3a=True;worst=0
for _ in range(60):
    y=float(rng.uniform(.02,1.6)); n=400; t=terms(y,n); C=np.cumsum(t); N=np.arange(1,n+1)
    for i in(1,3,10,40): b2&=(abs(C[i-1:]-C[i-1])<=2*3**.5/i**.5).all()
    A=np.cumsum(t*(-1.)**(N+1)); K=int(pi/y)
    T0=np.array([sg(k,k*(pi-y))/k for k in(1,2,3,4,5)]); assert np.allclose(np.cumsum(T0),A[:5],atol=1e-9)
    b3a&=(np.diff(t[:K])<=1e-13).all() and (A[:K]>0).all() and all((A[p-1:K]>=A[p-1]-1e-13).all() for p in range(2,K+1,2))
    for N0 in range(1,300,7):
        m=int((N0+1)*y/pi)
        if m>=1:
            B=3**.5*(y/pi)**1.5*(2*m+1.5)/m**1.5; r=abs(A[N0-1:]-A[N0-1]).max()/B; worst=max(worst,r); b3&=r<=1
    for p in range(2,K+1,2): b3&=(A[p-1:]>=A[p-1]-3.5*3**.5*(y/pi)**1.5).all()
T("L2",b2); T("L3a",b3a); T("L3b,c",b3); print("   worst ratio L3b",worst)
T("zeta tail",all(sum(j**-1.5 for j in range(m,20000))+2/20000**.5<=m**-1.5+2*m**-.5<=(2*m+1.5)/m**1.5 for m in range(1,40)))
H=lambda v:2.6*v/(v+2.6)
v=np.linspace(0,1000,200001); T("L4 quartic",((1+.51*v**3)*2.6**4<=(v+2.6)**4*(1+1e-14)).all())
T("L4 cube root",.05**(1/3)<=.369); T("L4 3.25",1.2/.369>3.25); T("L4 H",H(3.25)>=1.444 and .369**2<.137 and 1.444-.137>=1.3)
T("L4 K",pi-.05>3.09); T("L4 tail",2*3**.5/3.09**.5*.369**.5<1.2)
g=True
for x in np.geomspace(1e-4,.05,12):
    xi=x**(1/3); L=int(1.2/x); k=np.arange(1,min(L,3000)+1)
    tv=np.array([sg(int(j),j*x)/j for j in k[::max(1,len(k)//200)]]); kk=k[::max(1,len(k)//200)]; g&=(tv>=xi*(H((kk+1)*xi**2)-H(kk*xi**2))-1e-15).all()
T("L4 term bound",g)
R=lambda j,y:(1+.43*j**3*y*y)**-.5; g5=True;o=True
for y in np.geomspace(1e-3,.02,10):
    for k in range(11,int(.9/y)):
        gk=sg(k,k*y)/(k*y); g1=sg(k+1,(k+1)*y)/((k+1)*y); g5&=y*(gk-g1)>=.3*y*(R(k+1,y)-R(k+3,y))-1e-15; o&=gk>=g1>=R(k+1,y)>=R(k+3,y); o&=1/g1**2-1/gk**2>=(3*k*k+3*k+1)/3*y*y-1e-9
T("(5)",g5); T("order and square step",o)
T("0.129 step",all(.129*(6*k*k+24*k+26)<=(3*k*k+3*k+1)/3 for k in range(11,100000)) and not .129*(6*100+240+26)<=331/3)
T("cubes",all((k+3)**3-(k+1)**3==6*k*k+24*k+26 for k in range(50)))
a=(1+.43*12**3/2500)**-.5; b=(1+.43*.9**3*50)**-.5; print("   R12,Rlast",a,b); T("R",a>.877 and b<.246 and .3*(.877-.246)>.189)
T("tail .155",3.5*3**.5*(1/pi)**1.5*.02**.5<.155)
C=float(quad(lambda v:1/mp.sqrt(1+v**3/3),[0,1,10,100,inf])); T("C",abs(C-4.0446)<1e-3)
e=1e-2
for d1,d2 in((5,1),(4,1),(1,1),(3,2)):
    s=lambda k,z:mp.mpf(z) if k==0 else mp.sin(s(k-1,z))
    print("   ",d1,d2,float((s(d1,e)-s(d2,2*e)/2)/e**3),2*d2/3-d1/6)
T("depth 5,1 fails",float(sg(5,.05)-sg(1,.1)/2)<0)
import json; P=json.load(open("growing_depth_cells.json")); L=[r for r in P if not r[0][0]]; Y=[r for r in P if r[0][0]]
T("cells",(sum(len(r[2])-1 for r in L),sum(len(r[2])-1 for r in Y),max(r[1][0] for r in P))==(202,610,45))
T("ranges",L[0][0][1]<=.05 and L[-1][0][2]>=1.6 and Y[0][0][1]<=.02 and Y[-1][0][2]>=pi-1.6)
print("ALL OK" if ok else "SOMETHING FAILED")
