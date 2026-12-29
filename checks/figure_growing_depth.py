"""Draws growing-depth.png: one more sine with each term, against 37 sines in every term. 420 terms."""
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
x0=839*np.pi/1260; n=420
xs=np.unique(np.r_[np.linspace(0,np.pi,3601),np.linspace(x0-.01,x0+.01,401),x0]); G=0*xs; F=0*xs
for k in range(1,n+1):
    s=np.sin(k*xs); g=s.copy(); f=s.copy()
    for _ in range(k-1): g=np.sin(g)
    for _ in range(36): f=np.sin(f)
    G+=g/k; F+=f/k
i=np.where(xs==x0)[0][0]; d=np.degrees(xs)
print("at",d[i],"fixed 37:",F[i],"growing:",G[i]); print("min fixed",F[1:-1].min(),"min growing",G[1:-1].min(),"max",G.max(),F.max())
assert F[i]<0 and G[1:-1].min()>0
plt.rcParams.update({"font.family":["Segoe UI","DejaVu Sans"],"font.size":13,"text.color":"#1c1c1c"})
fig,ax=plt.subplots(figsize=(10,5.6),dpi=200); A,B="#2a62b5","#c8551b"
ax.axhline(0,color="#333",lw=1.2); ax.plot(d,G,color=A,lw=2.6); ax.plot(d,F,color=B,lw=2.6)
ax.text(83,1.21,"One more sine with each term",color="#1c1c1c",fontsize=15,weight="bold"); ax.text(83,1.135,"stays above zero, however many terms you add",color="#555")
ax.text(39,.70,"37 sines in every term",fontsize=15,weight="bold"); ax.text(39,.625,"dips below zero near 120°",color="#555")
ax.plot(d[i],F[i],"o",color=B,ms=9,mec="white",mew=2,zorder=6)
ax.annotate(f"{F[i]:.4f} at {d[i]:.2f}°\n(too small to see here)".replace("-","−"),(d[i],F[i]),(d[i]-3,-.21),ha="center",va="center",fontsize=11.5,color="#333",arrowprops=dict(arrowstyle="-",color="#777",lw=1,shrinkB=6))
ax.plot([34.5,37.5],[.725,.725],color=B,lw=4); ax.plot([78.5,81.5],[1.235,1.235],color=A,lw=4)
ax.set(xlim=(0,180),ylim=(-.3,1.35),xticks=range(0,181,30),yticks=[0,.5,1]); ax.set_xticklabels([f"{t}°" for t in range(0,181,30)])
ax.set_xlabel("angle x"); ax.set_ylabel(f"sum of the first {n} terms")
for s in("top","right","bottom"): ax.spines[s].set_visible(False)
ax.grid(axis="y",color="#e8e8e8",lw=.8); ax.set_axisbelow(True); fig.tight_layout(); fig.savefig("../growing-depth.png")
