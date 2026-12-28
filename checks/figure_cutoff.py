"""Draws figure.png: 36 against 37 nested sines, 420 terms."""
import numpy as np, matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.family":["Segoe UI","DejaVu Sans"],"font.size":12,"axes.edgecolor":"#9aa3b2","axes.spines.top":False,"axes.spines.right":False})
ink,mut,blue,org="#1c2430","#5b6577","#1b559f","#d9591c"
def total(x,r,n=420):
    f=np.outer(np.arange(1,n+1),x)
    for _ in range(r): f=np.sin(f)
    return (f/np.arange(1,n+1)[:,None]).sum(0)
d=np.pi/180; full=np.linspace(.02,179.98,3000); near=np.linspace(119.8,119.92,1200)
F=total(full*d,36); A=total(near*d,36); B=total(near*d,37)
print("minimum near 120 degrees: 36 sines %.6f, 37 sines %.6f"%(A.min(),B.min())); assert A.min()>0>B.min() and F.min()>0
fig,(a,b)=plt.subplots(1,2,figsize=(12,6),gridspec_kw={"wspace":.22}); fig.subplots_adjust(top=.76,bottom=.12,left=.065,right=.975)
fig.text(.065,.93,"36 nested sines stay above zero. 37 do not.",fontsize=21,weight="bold",color=ink)
fig.text(.065,.86,"Take the sine of kx again and again, divide by k, and add up k = 1 to 420",fontsize=13,color=mut)
a.plot(full,F,color=blue,lw=2); a.axhline(0,color=mut,lw=1); a.set(xlim=(0,180),ylim=(-.06,.95)); a.set_title("36 sines, every angle",loc="left",weight="bold",color=ink)
a.set_xticks([0,60,120,180]); a.set_xticklabels(["0°","60°","120°","180°"]); a.set_ylabel("Total",color=mut)
a.annotate("Closest call,\njust below 120°",xy=(119.9,.004),xytext=(66,.06),color=ink,ha="left",arrowprops=dict(arrowstyle="-",color=mut,lw=1))
b.axhspan(-.002,0,color="#f6e3da",lw=0); b.axhline(0,color=mut,lw=1); b.plot(near,A,color=blue,lw=2.2,label="36 sines"); b.plot(near,B,color=org,lw=2.2,label="37 sines")
b.set(xlim=(119.8,119.92),ylim=(-.002,.012)); b.set_title("Zoomed in just below 120°",loc="left",weight="bold",color=ink); b.legend(frameon=False,loc="upper center",labelcolor=ink)
b.set_xticks([119.8,119.84,119.88,119.92]); b.set_xticklabels(["119.80°","119.84°","119.88°","119.92°"]); b.text(119.803,-.0011,"Below zero",color="#8a3510",va="center")
for ax in(a,b): ax.tick_params(colors=mut); ax.grid(axis="y",color="#e6e9ef",lw=.8); ax.set_axisbelow(True); ax.set_xlabel("x",color=mut)
fig.savefig("figure.png",dpi=160,facecolor="white")
