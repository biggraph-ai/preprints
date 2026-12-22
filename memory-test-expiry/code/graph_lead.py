# Leads, required margins and real score shifts (Table 2). Needs the HippoRAG question sets, see README.md.

import json,re,numpy as np,scipy.sparse as sp,time
from scipy.stats import binom
from scipy.optimize import brentq
H='data/hipporag/'
stop=set("a an the of to in on for and or is are was were be been do does did what when where who which how why with at by from as it its that this these those i you he she they we me my your his her their our has have had not no yes so but if about would could can will just s t m re ve d ll".split())
words=lambda s:set(w for w in re.findall(r"[^\W_]+",s.lower()) if w not in stop)
def names(s):  # capitalised spans + years: a cheap stand-in for extracted entities
    return set(x.lower() for x in re.findall(r"(?:[A-Z][\w'’.-]+)(?:\s+(?:of|the|de|and)?\s*[A-Z][\w'’.-]+)*|\b\d{4}\b",s) if x.lower() not in stop)
docs={}; Qs=[]
for d in('musique','2wikimultihopqa','hotpotqa'):
    for p in json.load(open(H+d+'_corpus.json')): docs.setdefault((p['title'],re.sub(r'\W','',p['text'])[:80]),p['title']+'. '+p['text'])
ids={k:i for i,k in enumerate(docs)};text=list(docs.values());bt={}
for (t,_),i in ids.items(): bt.setdefault(t,[]).append(i)
for d in('musique','2wikimultihopqa','hotpotqa'):
    for q in json.load(open(H+d+'.json')):
        if d=='musique': g=[ids.get((p['title'],re.sub(r'\W','',p['paragraph_text'])[:80])) for p in q['paragraphs'] if p.get('is_supporting')]
        else: g=[bt[t][0] if len(bt.get(t,[]))==1 else None for t in {s[0] for s in q['supporting_facts']}]
        if g and None not in g: Qs.append((q['question'],g,d))
rg=np.random.default_rng(0);Qs=[Qs[i] for i in rg.choice(len(Qs),500,replace=False)];nq=len(Qs)
print('passages',len(text),'questions',nq)
al=.5
def mk(fn):
    T=[fn(t) for t in text];V={w:i for i,w in enumerate(sorted(set().union(*T)))}
    r=[i for i,t in enumerate(T) for _ in t];c=[V[w] for t in T for w in t]
    B=sp.csr_matrix((np.ones(len(r),np.float32),(r,c)),shape=(len(text),len(V)));df=np.asarray(B.sum(0)).ravel()
    S=np.zeros((nq,len(V)),np.float32)
    for i,(q,_,_) in enumerate(Qs):
        for w in fn(q):
            if w in V:S[i,V[w]]=np.log(1+len(text)/df[V[w]])
    return B,S/np.maximum(S.sum(1,keepdims=True),1e-9)
def walk(B,S,idx,isnew=None,beta=None,it=30):
    """PageRank with restart on the word/passage graph; beta caps each old word's share going to new passages"""
    A=B[idx].tocsr();dp=np.maximum(np.asarray(A.sum(1)).ravel(),1);d=np.asarray(A.sum(0)).ravel();W=A
    if beta is not None:
        nw=np.asarray(A[isnew].sum(0)).ravel();od=d-nw;f=np.ones(len(d));m=(od>0)&(nw>0);f[m]=np.minimum(1,beta/(1-beta)*od[m]/nw[m])
        W=sp.vstack([A[~isnew],A[isnew]@sp.diags(f)]).tocsr()[np.argsort(np.r_[np.where(~isnew)[0],np.where(isnew)[0]])];d=np.asarray(W.sum(0)).ravel()
    P2T=(sp.diags(1/dp)@A).T.tocsr().astype(np.float32);T2P=(W@sp.diags(1/np.maximum(d,1e-9))).tocsr().astype(np.float32)
    t=al*S.T.copy();p=None
    for _ in range(it): p=(1-al)*(T2P@t);t=al*S.T+(1-al)*(P2T@p)
    return p.T,t.T
goldset=[g for _,g,_ in Qs]
def lead(p,pos,exclude=None):
    out=np.zeros(nq);rk=np.zeros(nq,int)
    for i,g in enumerate(goldset):
        gi=pos[g];gi=gi[gi>=0]
        if len(gi)==0: out[i]=np.nan;rk[i]=10**6;continue
        s=p[i];b=s[gi].max();m=np.ones(len(s),bool);m[gi]=False;rk[i]=(s[m]>=b).sum();out[i]=b-s[m].max()
    return out,rk
allg=np.unique(np.concatenate(goldset));bg=np.setdiff1d(np.arange(len(text)),allg);perm=rg.permutation(bg);t0=time.time()
res={}
for name,fn in(('words',words),('names',names)):
    B,S=mk(fn);S=np.asarray(S,np.float32);has=S.sum(1)>0
    print('\n==',name,'graph; questions with a link',has.sum(),'nodes',B.shape[1])
    for N in(2000,5000,10000,20000):
        no=N-len(allg);old=np.r_[allg,perm[:no]];pos=-np.ones(len(text),int);pos[old]=np.arange(len(old))
        p,t=walk(B,S,old);L,rk=lead(p,pos);first=(rk==0)&has;l=L[first];bmax=l*al/(2*(1-al))
        for gr in(.01,.10,.28):
            M=int(gr*N);new=perm[no:no+M]
            if len(new)<M: continue
            ix=np.r_[old,new];isn=np.r_[np.zeros(len(old),bool),np.ones(M,bool)];dold=np.asarray(B[old].sum(0)).ravel();dn=np.asarray(B[new].sum(0)).ravel();tau=np.where(dold>0,dn/np.maximum(dold+dn,1),0)
            p2,_=walk(B,S,ix);drift=np.abs(p2[:,:len(old)]-p).max(1);w=2*(1-al)/al*(t@tau)      # w = question-specific provable bound
            pos2=-np.ones(len(text),int);pos2[ix]=np.arange(len(ix));L2,r2=lead(p2,pos2)
            row=dict(first=first.sum(),lead_med=np.median(l),beta_med=np.median(bmax),pass1=np.mean(l>2*(1-al)/al*.01),pass01=np.mean(l>2*(1-al)/al*.001),maxshare=tau.max(),med_share_seed=np.median((S@tau)[first]),bound_med=np.median(w[first]),real_shift=np.median(drift[first]),pass_q=np.mean(l>w[first]),kept1=np.mean(r2[first]==0),kept5=np.mean(r2[first]<5))
            res[name,N,gr]=row;print(N,f'+{gr:.0%}',{k:(int(v) if k=='first' else float(f'{v:.3g}')) for k,v in row.items()},round(time.time()-t0),'s')
