# Checks of Theorems 1 to 6. The last part (Theorem 3 on real chats) needs LoCoMo, see README.md.
# The first Theorem 1 check uses ordinary floating point and shows 17 rounding misses of about 1e-6; the 60-digit repeat shows none.

import numpy as np, json, re, os
from scipy.stats import binom, hypergeom
from scipy.optimize import brentq, linprog
rng=np.random.default_rng(0)
phi=lambda k,n,p: binom.cdf(k-1,n,p)
inv=lambda k,n,r: brentq(lambda p:phi(k,n,p)-r,0,1,xtol=1e-15,rtol=1e-13)
# T1: phi_N(phi_n^-1(R)) <= R_N <= R_n for all k, random question mixes
bad=0;worst=1
for _ in range(20000):
    k=rng.integers(1,11);n=rng.integers(k+1,300);N=n+rng.integers(1,3000);m=rng.integers(1,8)
    p=10**rng.uniform(-5,0,m);w=rng.dirichlet(np.ones(m)*rng.choice([.2,1,5]))
    a=w@phi(k,n,p);b=w@phi(k,N,p)
    if a<1e-9 or a>1-1e-12: continue
    lo=phi(k,N,inv(k,n,a)); bad+=(b<lo-1e-8)or(b>a+1e-10); worst=min(worst,b-lo)
print('T1 violations',bad,'smallest margin',worst)
for k in(1,5,10): print('T1 95% at 1000, floor at 2000/10000, k',k,[round(phi(k,N,inv(k,1000,.95)),3) for N in(2000,10000)])
# T2: safe growth, perfect test with every answer ranked <=j now, top-k later
def grow(k,j,n,d,rho):
    p=inv(j,n,d); lo,hi=0,10**7
    while hi-lo>1:
        m=(lo+hi)//2
        if phi(k-j+1,m,p)>=rho: lo=m
        else: hi=m
    return lo
n=10000
for k,j in((1,1),(5,1),(5,2),(5,5),(10,1),(10,3)): print('T2 n=10000 k',k,'j',j,'safe extra',grow(k,j,n,.05,.95),'| any score, eta .02:',grow(k,j,n,.05*.02,.95))
# T2 validity + anytime: worst case, all questions share one beating event; nested tests
for k,j in((1,1),(5,1),(5,2)):
    ns=np.unique(np.geomspace(50,5000,40).astype(int)); g=[grow(k,j,int(x),.05,.95) for x in ns]; out=[]
    for p in np.geomspace(1e-4,.05,25):
        false=np.array([phi(k-j+1,M,p)<.95 for M in g]); inc=rng.binomial(np.diff(np.r_[0,ns])[None,:],p,(20000,len(ns))).cumsum(1)
        out.append((((inc<=j-1)&false).any(1)).mean())
    print('T2 anytime false-guarantee rate, worst over p, k',k,'j',j,round(max(out),4),'(limit .05)')
# T3 any score: heterogeneous + shared events
def t3(trials=4000):
    r=0
    for _ in range(trials):
        n_=400;k=5;j=1;m=200;G=rng.integers(1,20);pg=10**rng.uniform(-4,-1,G);grp=rng.integers(0,G,m)
        X=rng.binomial(n_,pg)[grp];A=(X<=j-1).mean();M=t3.M
        true=np.where(X<=j-1,phi(k-j+1,M,pg[grp]),0).mean(); r+=true<(A-.02)*.95-1e-12
    return r/trials
t3.M=grow(5,1,400,.001,.95); print('T3 failure rate',t3(),'(limit .05), M',t3.M)
# T4: exact knowledge at size n: gap = 2*best poly approx of x^N by degree n on [0,1]
def E(n,N):
    x=(1+np.cos(np.linspace(0,np.pi,1500)))/2;T=np.cos(np.outer(np.arccos(np.clip(2*x-1,-1,1)),np.arange(n+1)));f=x**N
    A=np.block([[T,-np.ones((len(x),1))],[-T,-np.ones((len(x),1))]])
    r=linprog(np.r_[np.zeros(n+1),1],A_ub=A,b_ub=np.r_[f,-f],bounds=[(None,None)]*(n+1)+[(0,None)],method='highs');return r.fun
for n_ in(10,20,40): print('T4 n',n_,[(N,round(2*E(n_,N),4),'bound',round(min(1,4*np.exp(-n_**2/N)),4)) for N in(int(n_**2/8),int(n_**2/4),n_**2,4*n_**2,20*n_**2)])
# T5 cliff, exact PPR on directed graph: cues a,b,c -> memories -> restart
def ppr(P,s,al): return al*np.linalg.solve(np.eye(len(s))-(1-al)*P.T,s)
def cl(M,thr,al=.5):
    # nodes a,b,c,e,r,new...
    n_=5+M;P=np.zeros((n_,n_));s=np.zeros(n_);gap=.1;wa=gap*(thr+1.5);wb=.2+gap;wc=.2;z=wa+wb+wc;s[:3]=np.array([wa,wb,wc])/z
    P[0,[3]+list(range(5,n_))]=1/(M+1);P[1,4]=1;P[2,3]=1;P[3:]=s
    v=ppr(P,s,al);return v[3]>np.delete(v[3:],0).max()
print('T5 thr 60:',[(M,bool(cl(M,60))) for M in(0,10,59,60,61,62,100,400)])
# T6 influence budget
wr=0
for _ in range(3000):
    n0=rng.integers(4,25);m=rng.integers(1,15);al=rng.uniform(.1,.9);be=rng.uniform(0,.5);t=n0+m
    P=rng.dirichlet(np.ones(n0)*.3,n0);P2=np.zeros((t,t));sh=be*rng.random(n0);P2[:n0,:n0]=P*(1-sh)[:,None];P2[:n0,n0:]=rng.dirichlet(np.ones(m),n0)*sh[:,None];P2[n0:]=rng.dirichlet(np.ones(t)*.3,m)
    s=rng.dirichlet(np.ones(n0)*.3);a=np.r_[ppr(P,s,al),np.zeros(m)];b=ppr(P2,np.r_[s,np.zeros(m)],al);wr=max(wr,np.abs(a-b).sum()/(2*(1-al)*be/al))
print('T6 max of change/bound',wr,'(must be <=1)')


from decimal import Decimal as De, getcontext
from math import comb
from collections import Counter
import scipy.sparse as sp
getcontext().prec=60
F=lambda k,n,p: sum((comb(n,i)*(p**i if i else De(1))*(1-p)**(n-i) for i in range(k)),De(0))
r2=np.random.default_rng(5);bad=0;mn=De(1)
for _ in range(300):
    k=int(r2.integers(1,11));n=int(r2.integers(k+1,120));N=n+int(r2.integers(1,600));m=int(r2.integers(1,6))
    p=[De(float(x)) for x in 10**r2.uniform(-5,-.01,m)];w=[De(float(x)) for x in r2.dirichlet(np.ones(m))];S=sum(w);w=[x/S for x in w]
    a=sum(x*F(k,n,y) for x,y in zip(w,p));b=sum(x*F(k,N,y) for x,y in zip(w,p));lo,hi=De(0),De(1)
    for _ in range(150):
        mid=(lo+hi)/2
        if F(k,n,mid)>a: lo=mid
        else: hi=mid
    d=b-F(k,N,hi);mn=min(mn,d);bad+=(d<-De(10)**-38)or(b>a+De(10)**-38)
print('T1 in 60 digits: 300 cases, violations',bad,'min margin %.2e'%mn)
def gg(P,al,A):
    n0=len(P);m=len(A);T=np.zeros((n0+m,n0+m))
    I=np.array([a['in'] for a in A]);T[:n0,:n0]=P*(1-I.sum(0))[:,None];T[:n0,n0:]=I.T
    for i,a in enumerate(A):
        lk=a['peer'] if m>1 else 0;T[n0+i,:n0]=a['out']*(1-lk)
        for j in range(m):
            if j!=i:T[n0+i,n0+j]=lk/(m-1)
    return T
viol=tight=0
for _ in range(1500):
    n0=int(rng.integers(5,20));m=int(rng.integers(1,10));al=rng.uniform(.2,.9);be=10**rng.uniform(-4,-.7);D=2*(1-al)*be/al
    P=rng.dirichlet(np.ones(n0)*.3,n0);s=rng.dirichlet(np.ones(n0)*.3)
    A=[{'in':be*rng.random(n0)/m,'out':rng.dirichlet(np.ones(n0)*.3),'peer':be*rng.random()} for _ in range(m)]
    base=ppr(P,s,al);full=ppr(gg(P,al,A),np.r_[s,np.zeros(m)],al);e=int(rng.integers(n0))
    old=(np.delete(base,e)>=base[e]-D).sum();fl=0
    for a in A:
        v=ppr(gg(P,al,[a]),np.r_[s,0],al);fl+=v[-1]>=v[e]-D
    ab=(np.delete(full,e)>full[e]).sum();viol+=ab>old+fl;tight+=ab==old+fl
print('T6b graphs 1500 violations',viol,'met exactly',tight)
for k,j in((1,1),(5,1)): print('retests 1,000->1,000,000 k',k,'j',j,round(np.log(1000)/np.log(1+grow(k,j,10**5,.05,.95)/1e5),1))
J=json.load(open('data/locomo/locomo10.json'));stop=set("a an the of to in on for and or is are was were be been do does did what when where who which how why with at by from as it its that this these those i you he she they we me my your his her their our has have had not no yes so but if about would could can will just s t m re ve d ll".split())
tok=lambda s:[w for w in re.findall(r"[a-z0-9]+",str(s).lower()) if w not in stop]
txt=[];key={};conv=[]
for c,d in enumerate(J):
    for k in sorted([k for k in d['conversation'] if re.fullmatch(r'session_\d+',k)],key=lambda x:int(x[8:])):
        for t in d['conversation'][k]: key[(c,t['dia_id'])]=len(txt);txt.append(tok(t['speaker']+' '+t.get('text','')));conv.append(c)
Q=[(tok(q['question']),key[(c,q['evidence'][0])],c) for c,d in enumerate(J) for q in d['qa'] if q.get('category')!=5 and len(q.get('evidence',[]))==1 and (c,q['evidence'][0]) in key]
M_=len(txt);df=Counter(w for t in txt for w in set(t));avg=np.mean([len(t) for t in txt]);V={w:i for i,w in enumerate(df)};R=[];Cc=[];W=[]
for i,t in enumerate(txt):
    for w,c in Counter(t).items(): R.append(i);Cc.append(V[w]);W.append(np.log(1+(M_-df[w]+.5)/(df[w]+.5))*c*2.2/(c+1.2*(.25+.75*len(t)/avg)))
X=sp.csr_matrix((W,(R,Cc)),shape=(M_,len(V)));Q=[q for q in Q if any(w in V for w in q[0])];S=np.zeros((len(Q),len(V)))
for i,(w,_,_) in enumerate(Q):
    for x in w:
        if x in V:S[i,V[x]]+=1
sc=np.asarray((X@S.T)).T;ev=np.array([q[1] for q in Q]);qc=np.array([q[2] for q in Q]);cv=np.array(conv)
beats=sc>sc[np.arange(len(Q)),ev][:,None]
evu=np.unique(ev);bg=np.setdiff1d(np.arange(M_),evu);fixed=beats[:,evu].sum(1);n0=2000;eta=.02;Mx=grow(5,1,n0,.05*eta,.95)
print('questions',len(Q),'background',len(bg),'tested',n0,'allowed growth',Mx)
def rep(name,orders,mask=None):
    z=[]
    for o in orders:
        a=(fixed+beats[:,o[:n0]].sum(1))==0;b=beats[:,o[n0:n0+Mx]].sum(1)<=4;z.append((a.mean(),(a&b).mean()))
    z=np.array(z);pr=(z[:,0]-eta)*.95;print(name,'pass',z[:,0].mean().round(3),'kept',z[:,1].mean().round(3),'promised',pr.mean().round(3),'broken',(z[:,1]<pr).mean(),'worst margin',(z[:,1]-pr).min().round(3))
rep('random order',[np.random.default_rng(i).permutation(bg) for i in range(200)])
rep('one whole conversation after another',[np.concatenate([bg[cv[bg]==c] for c in np.random.default_rng(i).permutation(10)]) for i in range(200)])
# hardest natural case: for each conversation, its own background arrives only after the test; ask only its questions
for c in range(10):
    own=bg[cv[bg]==c];oth=bg[cv[bg]!=c];q=qc==c;ee=np.unique(ev[q]);r3=np.random.default_rng(c);fx=beats[np.ix_(q,ee)].sum(1)
    pre=r3.permutation(oth)[:n0];g=own[:Mx];a=(fx+beats[np.ix_(q,pre)].sum(1))==0;b=beats[np.ix_(q,g)].sum(1)<=4
    print('late own conversation',c,'q',q.sum(),'added',len(g),'pass',a.mean().round(3),'kept',(a&b).mean().round(3),'promised',round((a.mean()-eta)*.95,3))
