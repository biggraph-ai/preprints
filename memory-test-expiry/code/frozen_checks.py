# Expiry tables, the drift allowance, the optimality claim of Theorem 2, and Theorem 7.
# The first Theorem 7 simulation never puts the evidence at risk; the second one is the one quoted in the paper.

import numpy as np
from scipy.stats import binom
from scipy.optimize import brentq
F=lambda k,n,p: binom.cdf(k-1,n,p)
def grow(k,j,n,d,rho,tau=0.):
    p=brentq(lambda p:F(j,n,p)-d,0,1,xtol=1e-15,rtol=1e-13)+tau
    if F(k-j+1,1,p)<rho: return 0
    lo,hi=0,1
    while F(k-j+1,hi,p)>=rho: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if F(k-j+1,m,p)>=rho: lo=m
        else: hi=m
    return lo
print('expiry n=10000',[(j,k,grow(k,j,10000,.05,.95)) for j,k in((1,1),(5,5),(2,5),(1,5),(3,10),(1,10))])
print('expiry by n (1,1),(1,5):',[(n,grow(1,1,n,.05,.95),grow(5,1,n,.05,.95)) for n in(1000,4000,10000,100000)])
print('T3 n=10000 eta2%',grow(5,1,10000,.001,.95),'n=4000',grow(5,1,4000,.001,.95))
print('drift n=10000 (1,5)',[(t,grow(5,1,10000,.05,.95,t)) for t in(0,1e-5,1e-4,3e-4,1e-3)])
# optimality, j=1: p just below p*, all questions share one event: P(false promise) if M+1 were promised
for k in(1,5):
    n=10000;p=brentq(lambda p:F(1,n,p)-.05,0,1,xtol=1e-16);q=p*(1-1e-7);M=grow(k,1,n,.05,.95);print('optimal k',k,'kept at M',F(k,M,p),'kept at M+1',F(k,M+1,q),'pass prob',F(1,n,q))
# frozen links, exact PageRank on random bipartite graphs. Freeze n0, hold out h, pass, then add M. Worst single shared event found from many graphs.
rng=np.random.default_rng(3);al=.5;V=60;h=60;d=.05;rho=.9
Ms=grow(3,1,h,d,rho);print('frozen sim: h',h,'k 3 j 1 M',Ms)
false=tot=0;same=0;worst=0;rates=[]
zipf=1/np.arange(1,V+1)**.8;zipf/=zipf.sum()
draw=lambda m:np.array([np.isin(np.arange(V),rng.choice(V,5,replace=False,p=zipf)) for _ in range(m)],float)
for g in range(60):
    A=draw(30);dw=A.sum(0);s=np.zeros(V);s[rng.choice(np.flatnonzero(A[0]),2,replace=False)]=.5
    W=np.where(dw>0,1/np.maximum(dw,1),1.);P=(A/A.sum(1,keepdims=True)).T@np.eye(30)
    # t = al s + (1-al) (D^-1 A_row)^T p ; p=(1-al) A W t
    T=al*np.linalg.solve(np.eye(V)-(1-al)**2*(A/A.sum(1,keepdims=True)).T@(A*W),s);sc=(1-al)*(A*W)@T
    e=int(sc.argmax());a=(np.delete(sc,e)>=sc[e]).sum()
    pool=draw(20000);p=(((1-al)*(pool*W)@T)>=sc[e]).mean()     # each new memory is scored alone from the frozen vector
    pas=a+rng.binomial(h,p,4000)<1;rates.append(p)
    bad=binom.cdf(2-a,Ms,p)<rho
    r=pas.mean()*bad;worst=max(worst,r)
print('frozen: outrank chance range',min(rates),max(rates),'worst false-promise rate over 60 graphs',worst,'limit',d)


import numpy as np
from scipy.stats import binom
from scipy.optimize import brentq
F=lambda k,n,p: binom.cdf(k-1,n,p)
def grow(k,j,n,d,rho):
    p=brentq(lambda p:F(j,n,p)-d,0,1,xtol=1e-15,rtol=1e-13);m=0
    while F(k-j+1,m+1,p)>=rho: m+=1
    return m
rng=np.random.default_rng(4);al=.5;V=60;d=.05;rho=.9;k,j=4,2
z=1/np.arange(1,V+1)**.8;z/=z.sum()
def words5(m): # m memories of 5 distinct words, Zipf-weighted
    g=np.log(z)-np.log(-np.log(rng.random((m,V))));return np.argpartition(-g,5,1)[:,:5]
def onehot(I): A=np.zeros((len(I),V));np.put_along_axis(A,I,1.,1);return A
R=4000;H=120;sizes=[20,40,60,80,100,120];Ms=[grow(k,j,h,d,rho) for h in sizes];print('sizes',sizes,'growth',Ms,flush=True)
pool=np.concatenate([words5(48000) for _ in range(R*H//48000)])   # one pool of arrivals, scored afresh for each frozen graph
one=[];nest=[];ps=[];nb=0
for g in range(300):
    A=onehot(words5(12));dw=A.sum(0);W=np.where(dw>0,1/np.maximum(dw,1),1.);Pm=A/A.sum(1,keepdims=True);s=np.zeros(V);s[rng.choice(np.flatnonzero(A[0]),3,replace=False)]=1/3
    T=al*np.linalg.solve(np.eye(V)-(1-al)**2*Pm.T@(A*W),s);sc=(1-al)*(A*W)@T
    e=int(np.argsort(-sc)[rng.integers(0,2)]);a=int((np.delete(sc,e)>=sc[e]).sum())
    if a>=j: continue
    b=((1-al)*(W*T)[pool].sum(1)>=sc[e]-1e-12);p=b.mean();ps.append(p)
    B=b.reshape(R,H).cumsum(1)[:,[x-1 for x in sizes]]
    bad=np.array([F(k-j+1,M,p)<rho for M in Ms]);nb+=bad.any()
    P=(a+B<j)&bad;one.append(P.mean(0).max());nest.append(P.any(1).mean())
print('graphs',len(ps),'outrank chance quantiles',np.quantile(ps,[0,.25,.5,.75,1]).round(4),'graphs where some promise would be false',nb)
print('worst false promise rate, one test',max(one),'any of 6 tests',max(nest),'limit',d)
