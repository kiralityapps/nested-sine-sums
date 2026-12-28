"""Certificate for S_n(x) >= (1/2) sin x (1+cos x), all n>=1, 0<x<pi.  L=sin x(1+cos x), c=cos x, N=n+1/2, y=pi-x.
A (n=2..20): s_n >= (3/5)L on (0,pi)            exact root counting of rational polynomials
B (n=2..20): middle region pi/3<=x<=2pi/3        exact root counting
C (n>=21)  : one-variable inequalities           outward-rounded intervals (mpmath.iv)
D          : rational constants for the outer region"""
import time
from fractions import Fraction as F
from math import factorial
from sympy import Poly, symbols, Rational as Q
from mpmath import iv
T=time.time(); c=symbols('c'); q=lambda f:Q(f.numerator,f.denominator)
B=F(27245,10000); assert B*B-F(31416,20000)*B-F(31416,10000)>0            # |s_n|<=B (Lemma 1)
def J(m,k): return sum(F((-1)**j,2**(m+2*j)*factorial(j)*factorial(m+j)) for j in range(k))
J1=J(1,4); J3=J(3,3); eps=F(1,2**9*6*720)                                  # J1 below the true value; J3 above it by < eps
R=lambda M:F(1,2**M*factorial(M))/(1-F(1,4*(M+1)*(M+2)))
nmax=20; U=[Poly(1,c),Poly(2*c,c)]
while len(U)<3*nmax: U.append(Poly(2*c,c)*U[-1]-U[-2])
def positive(p,a,b):  # p>0 on [a,b], exactly
    return p.eval(a)>0 and p.eval(b)>0 and p.count_roots(a,b)==0
kap=q((2*eps*B+2*B*R(5))*F(11548,10000)); assert F(11548,10000)**2>F(4,3)  # 1/sin x <= 2/sqrt3 < 1.1548 in the middle
s=Poly(0,c); s3=Poly(0,c)
for n in range(1,nmax+1):
    s+=U[n-1]*Q(1,n); s3+=U[3*n-1]*Q(1,n)
    if n==1: continue
    p=s-Poly(Q(3,5)*(1+c),c)
    if n%2==0: p,r=p.div(Poly(1+c,c)); assert r.is_zero
    assert positive(p,-1,1),("A",n)
    m=s*q(2*J1)+s3*q(2*J3)-Poly(Q(1,2)*(1+c)+kap,c)
    assert positive(m,-Q(1,2),Q(1,2)),("B",n)
print("A,B exact ok n=2..%d  %.1fs"%(nmax,time.time()-T))
# D: pi/M<=delta<pi/3, M>=5:  (6/5)J1 L - 2B R_M >= L/2, with L>=8/M^3; induction factor (7/5)^3/168<1
assert (F(6,5)*J1-F(1,2))*F(8,125)>=2*B*R(5); assert F(7,5)**3<168; print("D exact ok, slack x%.3f"%float((F(6,5)*J1-F(1,2))*F(8,125)/(2*B*R(5))))
# C
iv.dps=20; f=lambda z:iv.mpf(z.numerator)/z.denominator; pi=iv.pi; N=iv.mpf('21.5')
def low(x): return (pi-x)/2-(1/iv.sin(x/2)-iv.mpf('0.5'))/N                # s_n>=low for all n>=21
Lf=lambda x:iv.sin(x)*(1+iv.cos(x))
def check(g,a,b,k):
    m=9
    for i in range(k):
        x=iv.mpf([a+(b-a)*i/k,a+(b-a)*(i+1)/k]); v=g(x).a; assert v>0,(float(x.a),v); m=min(m,float(v))
    return m
a1=check(lambda x:low(x)-f(F(3,5))*Lf(x),0.3,2.8416,6000)
a2=check(lambda x:2*f(J1)*low(x)-2*f(J3)*f(B)-2*f(B*R(5))-Lf(x)/2,1.047,2.0945,4000)
print("C interval ok; smallest margins %.4f %.4f"%(a1,a2),"%.1fs"%(time.time()-T))
# C, ends, all n>=21 (hand inequalities, constants checked here)
assert (pi/2-iv.mpf('0.15')-(iv.mpf(2)/pi)/(1-iv.mpf('0.09')/24)-iv.mpf('0.36')).a>0   # pi/n<=x<=0.3 (uses n/N<1)
assert (iv.mpf('0.5')-(2/pi)*(1/iv.cos(iv.mpf('0.15'))-iv.mpf('0.5'))-iv.mpf('0.027')).a>0                       # pi/(2N)<=y<=0.3
u=iv.mpf([0,1])*pi/43; assert (1/7-(iv.mpf(1)/8+iv.mpf(5)/384*u**2+iv.mpf(1)/100*u**4)).a>0 # 1/cos(u/2)<=1+u^2/7
k=iv.mpf('0.5')-(pi/2)**2/24; assert ((k*N**2-iv.mpf(1)/7)/6-iv.mpf('0.3')).a>0                                   # y<=pi/(2N), n even
print("C ends ok\nALL CHECKS PASSED %.1fs"%(time.time()-T))
