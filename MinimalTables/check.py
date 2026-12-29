"""Independent finite checks. Plain Python 3.11+, no dependencies. No calls to Lean."""
import json,sys,math,itertools,collections
from pathlib import Path

def need(x,data):
    if not x:raise ValueError(data)

def sg(S,N):
    S=sorted(set(S))
    need(all(d>0 for d in S),S)
    g=bytearray()
    for i in range(N):
        seen=set()
        for d in S:
            if d>i:break
            seen.add(g[i-d])
        n=0
        while n in seen:n+=1
        g.append(n)
    return bytes(g)

def four():
    rows=[]
    for a in range(2,8):
        p=5*a+1
        allowed=[*range(a,2*a+1),*range(3*a+1,4*a+2)]
        F={a,2*a,3*a+1}
        rules=[{*range(a,2*a+1),3*a+1}]+[F|{3*a+1+j}|set(range(a+1+j,2*a)) for j in range(1,a+1)]
        w=bytes([0]*a+[1]*a+[2]*a+[0]+[3]*(a-1)+[1]+[4]*(a-1)+[2])
        need([d for d in range(1,p) if all(w[(x+d)%p]!=w[x] for x in range(p))]==allowed,a)
        count=0
        for mask in range(1<<len(allowed)):
            T={x for i,x in enumerate(allowed) if mask>>i&1}
            valid=sg(T,2*p)==2*w
            need(valid==any(M<=T for M in rules),(a,T))
            count+=valid
        need(3*count==5*4**(a-1)+1,a)
        rows.append([a,1<<len(allowed),count])
    return rows

def bits(n):
    while n:
        t=n&-n
        yield t.bit_length()-1
        n-=t

def transversals(w):
    p=len(w)
    allowed=(1<<p)-2
    # Bit i of a shifted mask denotes moving back by distance i.
    back=[0]*4
    for i,t in enumerate(w):back[t]|=1<<(p-i)
    for i,t in enumerate(w):allowed&=~((back[t]|(back[t]<<p))>>(p-i))
    edges={allowed&(back[k]>>(p-i)) for i,t in enumerate(w) for k in range(t)}
    need(0 not in edges,w)
    forced=sum(v for v in edges if v.bit_count()==1)
    M=[forced]
    for e in sorted(edges,key=lambda u:(u.bit_count(),u)):
        if e&forced:continue
        keep=[s for s in M if s&e]
        add={s|1<<j for s in M if not s&e for j in bits(e)}
        M=keep+[s for s in add if not any(s&v==v for v in keep)]
    for m in M:
        need(all(e&m for e in edges) and all(any(e&m==1<<v for e in edges) for v in bits(m)),m)
    return M

def period(a,b,c):
    # Direct transcription of the least period column of Manabe v3, tables 1 and 2.
    g=math.gcd(a,b,c)
    if g>1:
        t,p=period(a//g,b//g,c//g)
        return t,p*g
    r=c%(a+b)
    if a==1:
        if b%2: return ('unit odd',2 if c%2 else b+c)
        if r in (1,b):return 'unit inert',b+1
        if r%2:return 'unit odd residue',b+c
        if c==b+1:return 'unit additive',2*b
        if r==b-2:return 'unit short',c+1
        return 'no row',0
    k,e=divmod(b,a)
    if c==a+b:return ('add odd',2*b+a-e) if k%2 else ('add even',a*(2*b+e))
    if b<=2*a:
        if a<=r<=b:return 'small inert',a+b
        if r==0 or b<r:return 'small A',c+a
        if b-a<=r<a:return 'small B',c+b
    elif e:
        if r in (a,b):return 'large inert',a+b
        if r==b-2*a:return 'large A',c+a
        if k%2 and e<=r%(2*a)<=a:return 'large odd B',c+b
        if not k%2 and a<=r%(2*a)<=a+e and r<=b+e:return 'large even B',c+b
    elif k%2:return 'harmonic',b+c
    return 'no row',0

def scan(bound):
    classes=collections.Counter()
    dist=collections.Counter()
    replays=long_count=0
    minimum=None
    for S in itertools.combinations(range(1,bound+1),3):
        a,b,c=S
        tag,p=period(a,b,c)
        classes[tag]+=1
        if not p:
            w=sg(S,3*c+1)
            need(w.find(w[:c],1)==-1,('unlisted short cycle',S))
            continue
        w=sg(S,p+c)
        need(w.find(w[:c],1)==p,('period',S,p))
        w=w[:p]
        M=transversals(w)
        lo=min(v.bit_count() for v in M)
        hi=max(v.bit_count() for v in M)
        dist[f'{lo}..{hi}']+=1
        need(lo<=3 and hi<=5,S)
        if lo==3 and hi==5:
            long_count+=1
            if minimum is None or p<minimum[0]: minimum=[p,list(S)]
        for m in M:
            D=list(bits(m))
            need(sg(D,2*p)==2*w,('replay',S,D))
            replays+=1
        if lo==3 and len(M)>1:
            need((b<=2*a and 2*a<c<=a+b) or (c==a+b and (b-1)%(2*a)>=a),('outside bands',S))
    return dict(max_step=bound,triples=sum(classes.values()),rows=dict(classes),min_max=dict(dist),
                minimal_replays=replays,five=long_count,first_five=minimum)

def family(m):
    M=4*m
    S=[2,M-1,M+1]; T=[2,6,M-1,M,M+5]; p=2*M-1
    w=bytes([0,0,1,1]*m+([2,2,3,3]*m)[:-1])
    need(sg(S,3*p)==sg(T,3*p)==w*3 and (w+w).find(w,1)==p,m)
    priv=[2,M+2,M+7,M+1,M+6]
    for d,n in zip(T,priv):
        need(w[n] and [t for t in T if t<=n and w[n-t]==0]==[d],(T,n))
        need(sg(set(T)-{d},p)!=w,(T,d))
    return dict(m=m,p=p,S=S,T=T,private=priv,word=''.join(map(str,w)) if m<=4 else None)

if __name__=='__main__':
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 48
    rows=four()
    res=dict(four=rows,four_candidates=sum(x[1] for x in rows),four_valid=sum(x[2] for x in rows),
        scan=scan(bound),witnesses=[family(m) for m in (3,4,5,9,17,125,1000)],status="PASS")
    print(json.dumps(res,indent=2,sort_keys=True))
