# Replay of real posts in time order; see protocol.md. Usage: replay.py plain|graph CUTOFF (first design)
# or replay.py plain|graph BASE WINDOW (second design: questions, evidence and scorer fixed on the base store before the test window)
# Data: github.com/taolei87/askubuntu (text_tokenized.txt.gz, train_random.txt) in data/askubuntu/, or the folder named by the variable DATA.
import gzip,json,os,re,sys,numpy as np,scipy.sparse as sp
from collections import Counter
from scipy.stats import binom
from scipy.optimize import brentq
DATA=os.environ.get('DATA','data/askubuntu/');mode=sys.argv[1];n=int(sys.argv[2]);win=int(sys.argv[3]) if len(sys.argv)>3 else 0;al=.5
stop=set("a an the of to in on for and or is are was were be been do does did what when where who which how why with at by from as it its that this these those i you he she they we me my your his her their our has have had not no yes so but if about would could can will just s t m re ve d ll".split())
tok=lambda s:[w for w in re.findall(r"[^\W_]+",s.lower()) if w not in stop]
ids=[];title=[];full=[]
for l in gzip.open(DATA+'text_tokenized.txt.gz','rt',encoding='utf8',errors='replace'):
    a=l.rstrip('\n').split('\t');ids.append(int(a[0]));title.append(tok(a[1]));full.append(title[-1]+tok(a[2] if len(a)>2 else ''))
o=np.argsort(ids);ids=[ids[i] for i in o];title=[title[i] for i in o];full=[full[i] for i in o];R={v:i for i,v in enumerate(ids)};N=len(ids)
b0=int(.8*n) if mode=='graph' and not win else n            # evidence must lie before b0
C=[]
for l in open(DATA+'train_random.txt'):
    a=l.split('\t');q=R[int(a[0])];g=[R[int(x)] for x in a[1].split() if int(x) in R]
    if q<n and any(x<b0 for x in g) and title[q]: C.append((q,g))
rng=np.random.default_rng(0);mq=500 if mode=='graph' else 1000
if len(C)>mq: C=[C[i] for i in rng.choice(len(C),mq,replace=False)]
Qp={q for q,_ in C};C=[(q,[x for x in g if x not in Qp]) for q,g in C];C=[(q,g) for q,g in C if any(x<b0 for x in g)];nq=len(C)
inmem=np.ones(N,bool);inmem[list(Qp)]=False
V={};r=[];c=[];v=[]
for i,t in enumerate(full):
    for w,k in Counter(t).items(): r.append(i);c.append(V.setdefault(w,len(V)));v.append(k)
X=sp.csr_matrix((np.array(v,np.float32),(r,c)),shape=(N,len(V)));L=np.asarray(X.sum(1)).ravel()
store=np.flatnonzero(inmem[:b0]);df=np.asarray((X[store]>0).sum(0)).ravel();n0=len(store)
if mode=='plain':
    idf=np.log(1+(n0-df+.5)/(df+.5));Y=X.copy();rr=np.repeat(np.arange(N),np.diff(X.indptr))
    Y.data=(Y.data*2.2/(Y.data+1.2*(.25+.75*L[rr]/L[store].mean()))).astype(np.float32);Y=(Y@sp.diags(idf.astype(np.float32))).tocsr()
    Q=sp.csr_matrix((np.ones(sum(len(set(title[q])) for q,_ in C),np.float32),([i for i,(q,_) in enumerate(C) for _ in set(title[q])],[V[w] for q,_ in C for w in set(title[q])])),shape=(nq,len(V)))
    sc=np.asarray((Y@Q.T).todense(),np.float32).T
else:
    B=(X>0).astype(np.float32).tocsr();S=np.zeros((nq,len(V)),np.float32)
    for i,(q,_) in enumerate(C):
        for w in set(title[q]): S[i,V[w]]=np.log(1+n0/max(df[V[w]],1))
    S/=S.sum(1,keepdims=True);A=B[store];d=np.maximum(df,1);f=np.where(df>0,1/d,1.).astype(np.float32)
    P2T=(sp.diags(1/np.maximum(np.asarray(A.sum(1)).ravel(),1))@A).T.tocsr().astype(np.float32);T2P=(A@sp.diags(f)).tocsr().astype(np.float32);t=al*S.T.copy()
    for _ in range(25): t=al*S.T+(1-al)*(P2T@((1-al)*(T2P@t)))
    sc=(1-al)*np.asarray((B@sp.diags(f)).tocsr().astype(np.float32)@t).T   # for stored posts this is their PageRank score; for later posts, the frozen score
beat=np.zeros((nq,N),bool)
for i,(q,g) in enumerate(C):
    e=max(sc[i,x] for x in g if x<b0);b=(sc[i]>=e) if e>0 else np.ones(N,bool);b&=inmem;b[g]=False;beat[i]=b
fixed=mode=='graph' or win>0;base=beat[:,:b0].sum(1) if fixed else np.zeros(nq,int)
start=b0 if fixed else 0;end=n+win;fresh=np.flatnonzero(inmem);fresh=fresh[fresh>=start];h=int((fresh<end).sum());seq=beat[:,fresh]
def grow(k,j,m0,d_,rho):
    p=brentq(lambda p:binom.cdf(j-1,m0,p)-d_,0,1,xtol=1e-16,rtol=1e-13);lo,hi=0,1
    while binom.cdf(k-j,hi,p)>=rho: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if binom.cdf(k-j,m,p)>=rho: lo=m
        else: hi=m
    return lo
cum=lambda m:base+seq[:,:m].sum(1);eta,dl,rho=.02,.05,.95
A1=float((cum(h)<1).mean());out=dict(mode=mode,cutoff=n,window=win,questions=nq,fresh_tested=h,first_now=round(A1,4),top5_now=round(float((cum(h)<5).mean()),4))
for k in(5,1):
    M=grow(k,1,h,dl*eta,rho);r2=float((cum(h+M)<k).mean());out[f'first->top{k}']=dict(M=M,bound=round((A1-eta)*rho,4),realized=round(r2,4),holds=r2>=(A1-eta)*rho,kept_of_first=round(float((cum(h+M)<k)[cum(h)<1].mean()),4))
M=out['first->top5']['M'];z=[]
for s in range(200):
    p=np.random.default_rng(s).permutation(h+M);a=((base+seq[:,p[:h]].sum(1))<1).mean();z.append((a,((base+seq[:,p].sum(1))<5).mean()))
z=np.array(z);out['shuffled']=dict(first=round(z[:,0].mean(),4),below_bound=int((z[:,1]<(z[:,0]-eta)*rho).sum()))
near=(base<20) if win else base+seq[:,:h].sum(1)<20                     # drift, on questions whose evidence is in the top 20 at the cutoff
hf=h//2;rate=lambda a,b:round(float(seq[near][:,a:b].mean()*1000),4)
out['outranks_per_1000']=dict(first_half=rate(0,hf),second_half=rate(hf,h),next_M=rate(h,h+M),all_later=rate(h,seq.shape[1]))
fr=cum(h)<1
S2=sp.csr_matrix(seq[:,:h+M].astype(np.int32));tot=np.asarray(S2.sum(1)).ravel();rt=[]
for s in range(1000):                            # ratio under random orders, repeating the selection when it used the test sample
    first=np.zeros(h+M,np.int32);first[np.random.default_rng(10**6+s).permutation(h+M)[:h]]=1
    c1=S2@first;sel=near if win else base+c1<20;rt.append(((tot-c1)[sel].sum()/M)/max(c1[sel].sum()/h,1e-12))
c1=np.asarray(S2[:,:h].sum(1)).ravel();ob=((tot-c1)[near].sum()/M)/(c1[near].sum()/h)
out['ratio']=dict(observed=round(float(ob),3),questions=int(near.sum()),shuffled_median=round(float(np.median(rt)),3),shuffled_95=[round(float(x),3) for x in np.quantile(rt,[.025,.975])],share_shuffled_at_least=round(float(np.mean(np.array(rt)>=ob)),3))
out['base_rivals']=dict(none=round(float((base==0).mean()),3),under5=round(float((base<5).mean()),3));out['first_count']=int(fr.sum())
out['later']={int(m):(round(float((cum(h+m)<1).mean()),3),round(float((cum(h+m)<5).mean()),3)) for m in(M,h,2*h,seq.shape[1]-h) if h+m<=seq.shape[1]}
print(json.dumps(out))
