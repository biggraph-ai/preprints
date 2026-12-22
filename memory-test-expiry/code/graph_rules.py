# Growth rules compared, caps exactly as in the theorem, question weights fixed from the stored passages. Usage: graph_rules.py words|names. Needs the HippoRAG question sets, see README.md.

import json,re,sys,numpy as np,scipy.sparse as sp,time
from scipy.stats import binom
from scipy.optimize import brentq
H='data/hipporag/';al=.5
stop=set("a an the of to in on for and or is are was were be been do does did what when where who which how why with at by from as it its that this these those i you he she they we me my your his her their our has have had not no yes so but if about would could can will just s t m re ve d ll".split())
words=lambda s:set(w for w in re.findall(r"[^\W_]+",s.lower()) if w not in stop)
def names(s): return set(x.lower() for x in re.findall(r"(?:[A-Z][\w'’.-]+)(?:\s+(?:of|the|de|and)?\s*[A-Z][\w'’.-]+)*|\b\d{4}\b",s) if x.lower() not in stop)
docs={};Qs=[];nk=lambda t,x:(t,re.sub(r'\W','',x)[:80])
for d in('musique','2wikimultihopqa','hotpotqa'):
    for p in json.load(open(H+d+'_corpus.json')): docs.setdefault(nk(p['title'],p['text']),p['title']+'. '+p['text'])
ids={k:i for i,k in enumerate(docs)};text=list(docs.values());bt={}
for (t,_),i in ids.items(): bt.setdefault(t,[]).append(i)
for d in('musique','2wikimultihopqa','hotpotqa'):
    for q in json.load(open(H+d+'.json')):
        g=[ids.get(nk(p['title'],p['paragraph_text'])) for p in q['paragraphs'] if p.get('is_supporting')] if d=='musique' else [bt[t][0] if len(bt.get(t,[]))==1 else None for t in {s[0] for s in q['supporting_facts']}]
        if g and None not in g: Qs.append((q['question'],g,d))
rg=np.random.default_rng(1);Qs=[Qs[i] for i in rg.choice(len(Qs),400,replace=False)]
late=np.zeros(400,bool);late[rg.choice(400,200,replace=False)]=True;gold=[np.array(g) for _,g,_ in Qs]
gE=np.unique(np.concatenate([g for g,l in zip(gold,late) if not l]));gL=np.setdiff1d(np.unique(np.concatenate([g for g,l in zip(gold,late) if l])),gE)
bg=rg.permutation(np.setdiff1d(np.arange(len(text)),np.r_[gE,gL]))
def grow(k,j,n,d,rho):
    p=brentq(lambda p:binom.cdf(j-1,n,p)-d,0,1,xtol=1e-15);lo,hi=0,10**7
    while hi-lo>1:
        m=(lo+hi)//2
        if binom.cdf(k-j,m,p)>=rho: lo=m
        else: hi=m
    return lo
t0=time.time();name=sys.argv[1];fn={'words':words,'names':names}[name]
T=[fn(t) for t in text];V={w:i for i,w in enumerate(sorted(set().union(*T)))}
B=sp.csr_matrix((np.ones(sum(map(len,T)),np.float32),([i for i,t in enumerate(T) for _ in t],[V[w] for t in T for w in t])),shape=(len(text),len(V)))
old=np.r_[gE,bg[:10000-len(gE)]];dold=np.asarray(B[old].sum(0)).ravel()
# question weights use the 10,000 stored passages only, and stay fixed while the store grows
S=np.zeros((400,len(V)),np.float32)
for i,(q,_,_) in enumerate(Qs):
    for w in fn(q):
        if w in V:S[i,V[w]]=np.log(1+len(old)/max(dold[V[w]],1))
S/=np.maximum(S.sum(1,keepdims=True),1e-9)
def walk(old,new=np.array([],int),beta=None,strict=False,it=25):
    A=B[np.r_[old,new]].tocsr();n0=len(old)
    if strict: A=(A@sp.diags((dold>0).astype(np.float32))).tocsr()   # words not yet in the graph stay out until the next test
    dp=np.maximum(np.asarray(A.sum(1)).ravel(),1);W=A
    if beta is not None:
        nw=np.asarray(A[n0:].sum(0)).ravel();od=np.asarray(A[:n0].sum(0)).ravel();f=np.ones(len(od));m=(od>0)&(nw>0);f[m]=np.minimum(1,beta/(1-beta)*od[m]/nw[m]);W=sp.vstack([A[:n0],A[n0:]@sp.diags(f)]).tocsr()
    d=np.maximum(np.asarray(W.sum(0)).ravel(),1e-9);P2T=(sp.diags(1/dp)@A).T.tocsr().astype(np.float32);T2P=(W@sp.diags(1/d)).tocsr().astype(np.float32);t=al*S.T.copy()
    for _ in range(it): p=(1-al)*(T2P@t);t=al*S.T+(1-al)*(P2T@p)
    return p.T,t.T
def frozen(items,t):
    f=np.where(dold>0,1/np.maximum(dold,1),1.);return (1-al)*np.asarray((B[items]@sp.diags(f)).astype(np.float32)@t.T).T
def ranks(sc,ix):
    pos=-np.ones(len(text),int);pos[ix]=np.arange(len(ix));o=np.full(400,10**6)
    for i,g in enumerate(gold):
        gi=pos[g];gi=gi[gi>=0]
        if len(gi) and sc[i][gi].max()>0:
            m=np.ones(len(ix),bool);m[gi]=False;o[i]=(sc[i][m]>=sc[i][gi].max()).sum()
    return o
p,t=walk(old)
for M in(1000,2800):
    new=np.r_[gL,bg[10000-len(gE):10000-len(gE)+M-len(gL)]];ix=np.r_[old,new]
    R={'full':ranks(walk(old,new)[0],ix),'frozen':ranks(np.hstack([p,frozen(new,t)]),ix)}
    for b in(.1,.01): R[f'cap {b:.0%} as in theorem']=ranks(walk(old,new,b,True)[0],ix)
    R['cap 1% relaxed']=ranks(walk(old,new,.01)[0],ix)
    print(name,'+',M,{a:(round(float((r[~late]<5).mean()),3),round(float((r[late]<5).mean()),3)) for a,r in R.items()},'(old, new)',round(time.time()-t0),'s',flush=True)
rest=bg[10000-len(gE):];r0=ranks(p,old);E=~late&(r0<10**6);fs=frozen(rest,t)
pos=-np.ones(len(text),int);pos[old]=np.arange(len(old));es=np.array([p[i][pos[g[pos[g]>=0]]].max() if (pos[g]>=0).any() else np.nan for i,g in enumerate(gold)]);bt_=fs>=es[:,None]
h=4000;Mx=grow(5,1,h,.001,.95);z=[]
for s in range(200):
    o=np.random.default_rng(s).permutation(len(rest));a=((r0+bt_[:,o[:h]].sum(1))==0)[E];b=((r0+bt_[:,o[:h+Mx]].sum(1))<5)[E];z.append((a.mean(),b.mean()))
z=np.array(z);pr=(z[:,0]-.02)*.95;print(name,'frozen: h',h,'added',Mx,'questions',int(E.sum()),'first',z[:,0].mean().round(3),'top5 after',z[:,1].mean().round(3),'bound',pr.mean().round(3),'realized below bound',int((z[:,1]<pr).sum()),'of 200',round(time.time()-t0),'s')
