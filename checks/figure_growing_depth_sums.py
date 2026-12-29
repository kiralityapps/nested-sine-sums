"""Draws Figure 1 of paper/growing-depth.tex."""
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
xs=np.linspace(0,np.pi,1801); T=0*xs; S={}
for k in range(1,1001):
    v=np.sin(k*xs)
    for _ in range(k-1): v=np.sin(v)
    T=T+v/k
    if k in(1,2,3,6,1000): S[k]=T.copy()
plt.rcParams.update({"font.family":["Cambria","DejaVu Serif"],"font.size":11})
f,ax=plt.subplots(figsize=(6.6,3.0),dpi=300)
col={1:"#8fb4e3",2:"#5f92d6",3:"#3a72c0",6:"#234f96",1000:"#c8551b"}
for n in S:
    assert S[n][1:-1].min()>0
    ax.plot(np.degrees(xs),S[n],color=col[n],lw=2.2 if n==1000 else 1.6,label=f"n = {n}",zorder=5 if n==1000 else 3)
ax.axhline(0,color="#444",lw=1)
ax.set(xlim=(0,180),ylim=(-.05,1.95),xticks=range(0,181,30),xlabel="x in degrees",ylabel="sum of the first n terms"); ax.legend(frameon=False)
for s in("top","right"): ax.spines[s].set_visible(False)
ax.grid(axis="y",color="#e6e6e6",lw=.7); ax.set_axisbelow(True); f.tight_layout(); f.savefig("../paper/growing-depth-figure.png")
print({n:float(S[n].max()) for n in S})
