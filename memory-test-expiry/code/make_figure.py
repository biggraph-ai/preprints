# Figure 1. It was styled with helpers that are not included here. Without them the figure has matplotlib's default style and no panel letters.

apply_figure_style = panel_letter = check_figure = lambda *a, **k: None   # styling helpers, not included
import numpy as np, matplotlib.pyplot as plt
from scipy.stats import binom
from scipy.optimize import brentq
apply_figure_style(sizes=(9,8,7))
F=lambda k,n,p: binom.cdf(k-1,n,p)
def grow(k,j,n,d=.05,rho=.95):
    p=brentq(lambda p:F(j,n,p)-d,0,1,xtol=1e-16,rtol=1e-13);lo,hi=0,1
    while F(k-j+1,hi,p)>=rho: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if F(k-j+1,m,p)>=rho: lo=m
        else: hi=m
    return lo
ns=np.unique(np.geomspace(1000,1e6,25).astype(int))
rules=['No rule','Frozen links','10% cap','1% cap'];wd=[93,90.5,47.5,6.5];nm=[53,48.5,18.5,11]   # Table 3
fig,(a,b)=plt.subplots(1,2,figsize=(7.1,2.8),gridspec_kw=dict(width_ratios=[1,1.05],wspace=.85))
for (j,k,lab,c,ls,f) in((1,10,'1st → top 10','#7A4FA3','-.',1.25),(1,5,'1st → top 5','#0B6FA4','-',.7),(1,1,'1st → 1st','#C2571A','--',1.25),(5,5,'top 5 → top 5','#444444',':',.85)):
    y=[grow(k,j,int(n)) for n in ns];a.plot(ns,y,ls=ls,c=c,lw=1.6);a.text(1.2e6,y[-1]*f,lab,color=c,fontsize=8,va='center')
a.set(xscale='log',yscale='log',xlabel='Memories tested',ylabel='Further growth covered',xlim=(850,1.15e6),ylim=(3,5e6))
a.set_xticks([1e3,1e4,1e5,1e6],['1k','10k','100k','1M']);a.set_yticks([10,1e3,1e5],['10','1k','100k']);a.minorticks_off();a.set_title('Room to slip buys growth')
y=np.arange(4)[::-1]
b.plot(wd,y+.1,'o',c='#0B6FA4',ms=6,label='word links');b.plot(nm,y-.1,'s',c='#C2571A',ms=5.5,label='name links')
b.set_yticks(y,rules);b.set(xlim=(0,100),ylim=(-.6,4.1),xlabel='New evidence found in the top 5 (%)');b.set_title('A cap hides new memories')
b.legend(loc='upper left',ncols=2,handletextpad=.2,columnspacing=1,borderaxespad=0)
panel_letter(a,'a');panel_letter(b,'b')
# Shows: Growth covered and cost of growth rules: line plot of further growth covered against memories tested for four rank rules; dot plot of new evidence found in the top 5 for four growth rules, word and name links. A 1% cap finds 41% with word links, frozen links 90.5%.
# Methods:
# 1. Solve the expiry theorem exactly for each tested size, at 95% confidence and a 95% target.
# 2. Take the share of late-arriving evidence ranked in the top 5 from the 10,000-passage comparison, after 10% growth.
# 3. Show both link types, 200 questions each, with no smoothing.
fig.savefig('figure1.png');check_figure(fig,'figure1.png',final_width_in=6.5,min_pt=7);plt.close(fig)
