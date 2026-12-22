# Early check on LoCoMo: how close a simple graph memory stays to the plain-memory formula. Needs LoCoMo, see README.md.
# The first "cliff" example below was badly built (recall 0 at every size); only the second, corrected one is used.

import json,re,os,numpy as np,scipy.sparse as sp,time
from scipy.stats import binom
from scipy.special import betaln,gammaln
from scipy.optimize import minimize,linprog
p='data/locomo/locomo10.json'
print('file visible',os.path.exists(p))
D=json.load(open(p)); rng=np.random.default_rng(0)
stop=set("a an the of to in on for and or is are was were be been do does did what when where who which how why with at by from as it its that this these those i you he she they we me my your his her their our has have had not no yes so but if about would could can will just s t m re ve d ll".split())
tok=lambda s:[w for w in re.findall(r"[a-z0-9]+",str(s).lower()) if w not in stop]
txt=[];key={}
for c,d in enumerate(D):
    for k,v in d['conversation'].items():
        if re.fullmatch(r'session_\d+',k):
            for t in v:
                key[(c,t['dia_id'])]=len(txt); txt.append(tok(t['speaker']+' '+t.get('text','')))
Q=[]
for c,d in enumerate(D):
    for q in d['qa']:
        if q.get('category')!=5 and len(q.get('evidence',[]))==1 and (c,q['evidence'][0]) in key: Q.append((tok(q['question']),key[(c,q['evidence'][0])]))
V={w:i for i,w in enumerate(sorted({w for t in txt for w in t}))}
M=len(txt); r=[];c=[]
for i,t in enumerate(txt):
    for w in t: r.append(i);c.append(V[w])
C=sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(M,len(V)))
B=(C>0).astype(float).tocsr(); df=np.asarray(B.sum(0)).ravel(); idf=np.log(1+(M-df+.5)/(df+.5))
L=np.asarray(C.sum(1)).ravel(); 
X=C.copy(); rr=np.repeat(np.arange(M),np.diff(X.indptr)); X.data=X.data*2.2/(X.data+1.2*(.25+.75*L[rr]/L.mean()))
Q=[q for q in Q if any(w in V for w in q[0])]
sel=rng.choice(len(Q),600,replace=False); Q=[Q[i] for i in sel]; nq=len(Q)
S=np.zeros((nq,len(V)))
for i,(w,_) in enumerate(Q):
    for x in w:
        if x in V: S[i,V[x]]=idf[V[x]]
S/=S.sum(1,keepdims=True); ev=np.array([e for _,e in Q])
print('memories',M,'terms',len(V),'single-evidence questions used',nq)
flat=np.asarray((X@S.T)).T           # fixed-IDF BM25: score independent of store
tie=rng.random(M)*1e-12
def ppr(idx,a=.5,it=25):
    A=B[idx]; dp=np.maximum(np.asarray(A.sum(1)).ravel(),1); dt=np.maximum(np.asarray(A.sum(0)).ravel(),1)
    P2T=sp.diags(1/dp)@A; T2P=(sp.diags(1/dt)@A.T).tocsr()
    t=S.T.copy(); s=S.T; pas=None
    for _ in range(it):
        pas=T2P.T@t*(1-a); t=a*s+(1-a)*(P2T.T@pas)
    return pas.T
# store: every evidence memory always present; background grows (nested), so evidence for other questions acts as fixed store
evu=np.unique(ev); bg=np.setdiff1d(np.arange(M),evu)
base=len(evu); sizes=[250,500,1000,2000,4000]; sizes=[s for s in sizes if s<=len(bg)]+[len(bg)]
print('fixed evidence memories',base,'background',len(bg))
reps=6; res={}
t0=time.time()
for m in ('flat','graph'):
    out=np.zeros((reps,len(sizes),nq),int); fx=np.zeros_like(out)
    for z in range(reps):
        perm=np.random.default_rng(100+z).permutation(bg)
        for j,n in enumerate(sizes):
            idx=np.concatenate([evu,perm[:n]]); sc=(flat[:,idx] if m=='flat' else ppr(idx))+tie[idx]
            e=np.searchsorted(evu,ev); es=sc[np.arange(nq),e][:,None]
            fx[z,j]=(sc[:,:base]>es).sum(1); out[z,j]=(sc[:,base:]>es).sum(1)
    res[m]=(out,fx); print(m,round(time.time()-t0,1),'s')
from scipy.stats import hypergeom
NB=sizes[-1]
for m,(o,f) in res.items():
    print('\n',m,'| fixed rivals above evidence, mean by size',f.mean((0,2)).round(2))
    for k in (1,5,10):
        act=((o+f)<k).mean((0,2)); 
        # thinning: from full-store ranks, predict each smaller size (exact if scores ignore the store)
        back=[np.mean([hypergeom.cdf(k-1-f[0,-1],NB,o[0,-1],n)]) for n in sizes]
        # forward: beta-binomial fit to background counts at n=500, with fixed rivals taken at n=500
        j=1;n0=sizes[j]; x=o[:,j].ravel()
        nll=lambda th:-np.mean(gammaln(n0+1)-gammaln(x+1)-gammaln(n0-x+1)+betaln(x+np.exp(th[0]),n0-x+np.exp(th[1]))-betaln(*np.exp(th)))
        th=minimize(nll,[-1,2],method='Nelder-Mead').x; a,b=np.exp(th); fw=[]
        for N in sizes:
            v=0
            for q in range(nq):
                need=k-1-f[0,j,q]
                if need<0: continue
                # posterior p | x at n0, extra N-n0 draws
                xs=o[:,j,q]
                if N>=n0:
                    tot=0
                    for xx in xs:
                        g=need-xx
                        if g<0: continue
                        i=np.arange(g+1);E=N-n0
                        if E==0: tot+=1;continue
                        A=a+xx;Bb=b+n0-xx
                        tot+=np.exp(gammaln(E+1)-gammaln(i+1)-gammaln(E-i+1)+betaln(i+A,E-i+Bb)-betaln(A,Bb)).sum()
                    v+=tot/len(xs)
            fw.append(v/nq if N>=n0 else np.nan)
        print(f' k={k} sizes {sizes}\n   actual   ',act.round(3),'\n   thinned  ',np.round(back,3),'\n   fwd(500) ',np.round(fw,3))
    k=5; ok=(o+f)<k
    print('  share of question-runs that go miss->hit as store grows, k=5 (impossible for fixed scores):',[(~ok[:,i]&ok[:,i+1]).mean().round(4) for i in range(len(sizes)-1)])
# --- bounds
print('\nfloor/ceiling check, k=1: R_n^(N/n)', .95**10,.95**2)
def lp(n,N,mu,tol,k=1):
    g=np.unique(np.r_[0,np.logspace(-7,0,1500)]); K=min(n,60)
    F=np.array([binom.pmf(i,n,g) for i in range(K)]+[binom.sf(K-1,n,g)]); y=F@np.array([np.interp(0,[0],[0])*0+w for w in mu(g)])
    c=binom.cdf(k-1,N,g); A=np.r_[F,-F]; b=np.r_[y+tol,-y+tol]; r=[]
    for s in (1,-1):
        z=linprog(s*c,A_ub=A,b_ub=b,A_eq=np.ones((1,len(g))),b_eq=[1],bounds=(0,1),method='highs'); r.append(s*z.fun if z.success else np.nan)
    return (F[:k]@mu(g)).sum(),c@mu(g),r
def mix(g):   # half never beaten, rest spread log-uniformly
    w=np.zeros(len(g)); w[0]=.5; h=(g>=1e-5)&(g<=1e-1); w[h]=.5/h.sum(); return w
for k in (1,5):
    for N in (2000,10000,100000,1000000):
        for tol in (1e-6,.01,.03): 
            a_,t_,r_=lp(1000,N,mix,tol,k); print('k',k,'n=1000 N',N,'tol',tol,'recall n',round(a_,3),'true N',round(t_,3),'range',np.round(r_,3))
# --- graph cliff
def cliff(n,wa,seed=0,a=.5):
    r=np.random.default_rng(seed); T=40; rows=[[0],[1]]  # 0 evidence via shared term 0; 1 rival via private term 1
    for _ in range(n): rows.append(([0] if r.random()<.5 else [])+list(2+r.choice(T,4,replace=False)))
    R=np.concatenate([[i]*len(x) for i,x in enumerate(rows)]);A=sp.csr_matrix((np.ones(len(R)),(R,np.concatenate(rows))),shape=(n+2,T+2))
    dp=np.asarray(A.sum(1)).ravel();dt=np.maximum(np.asarray(A.sum(0)).ravel(),1); s=np.zeros(T+2);s[0]=wa;s[1]=1-wa;t=s.copy()
    for _ in range(60): ps=(1-a)*((A@(t/dt)));t=a*s+(1-a)*(A.T@(ps/dp))
    return ps[0]>np.delete(ps,0).max()
for n in (100,500,1000,1500,2000,3000,10000): print('cliff n',n,'recall@1',np.mean([cliff(n,.999,s) for s in range(40)]))


def cliff(n,seed,wc=.010,wb=.012,a=.5):
    r=np.random.default_rng(seed);T=40
    rows=[[0,2],[1]]      # evidence: shared topic 0 + weak private cue 2; one rival: private cue 1
    for _ in range(n): rows.append(([0] if r.random()<.5 else [])+list(3+r.choice(T,4,replace=False)))
    R=np.concatenate([[i]*len(x) for i,x in enumerate(rows)]);A=sp.csr_matrix((np.ones(len(R)),(R,np.concatenate(rows))),shape=(n+2,T+3))
    dp=np.asarray(A.sum(1)).ravel();dt=np.maximum(np.asarray(A.sum(0)).ravel(),1)
    s=np.zeros(T+3);s[0]=1-wb-wc;s[1]=wb;s[2]=wc;t=s.copy()
    for _ in range(80): ps=(1-a)*(A@(t/dt));t=a*s+(1-a)*(A.T@(ps/dp))
    return 1+(np.delete(ps,0)>ps[0]).sum()
for n in (50,100,200,300,400,500,700,1000,2000,5000):
    rk=[cliff(n,s) for s in range(40)]; print('cliff n',n,'recall@1',np.mean(np.array(rk)==1),'mean rank',np.mean(rk))
# paired gap actual - thinned with question-bootstrap CI
bs=np.random.default_rng(1).integers(0,nq,(2000,nq))
for m,(o,f) in res.items():
    for k in (1,5,10):
        out=[]
        for j,n in enumerate(sizes[:-1]):
            act=((o[:,j]+f[:,j])<k).mean(0); th=hypergeom.cdf(k-1-f[0,-1],NB,o[0,-1],n); d=act-th
            ci=np.percentile(d[bs].mean(1),[2.5,97.5]); out.append(f'{n}: {d.mean():+.3f} [{ci[0]:+.3f},{ci[1]:+.3f}]')
        print(m,'k',k,out)
