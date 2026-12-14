from functools import lru_cache
from itertools import combinations
from math import comb

def step(e,a):
    c=[(a+i-1).bit_length() for i in range(3)]
    b=min(e+c[0], c[1])
    return b, min(e+c[1], c[2])-b

def table(caps,N):
    t={(0,0):0}
    for cap in caps:
        u={}
        for (v,e),d in t.items():
            for a in range(1,min(cap,N-v)+1):
                b,z=step(e,a)
                key=v+a,z
                u[key]=max(u.get(key,-1),d+b)
        t=u
    return {v:max(t.get((v,e),-1) for e in range(2))
            for v in range(len(caps),min(N,sum(caps))+1)}

def F(n,h):
    if n==h: return h-1
    q=1 << max(1,((n-h)//h).bit_length()-1)
    return h*q.bit_length()+(n-(q+1)*h)//q

def all_orders(n):
    def extend(rows):
        j=len(rows)
        if j==n:
            yield rows
            return
        for p in range(1<<j):
            if all(not (p>>i&1) or r&p==r for i,r in enumerate(rows)):
                yield from extend(rows+(p,))
    yield from extend(())

def exact(rows):
    n=len(rows)
    pairs=list(combinations(range(n),2))
    cuts=[]
    for u in range(1,(1<<n)-1):
        if all(not(u&r) or (u>>i&1) for i,r in enumerate(rows)):
            cuts.append(sum(1<<k for k,(i,j) in enumerate(pairs)
                           if ((u>>i)^(u>>j))&1))
    choices=sorted([(1<<k,set(c for c in cuts if c>>k&1))
                    for k in range(len(pairs))],key=lambda t:len(t[1]))
    @lru_cache(None)
    def f(R):
        if R==0: return 0
        for bit,group in choices:
            if R&bit:
                return 1+min(f(R&~c) for c in group)
    return f((1<<len(pairs))-1)

def rho(rows):
    n=len(rows)
    end=(1<<n)-1
    if not n:return 0
    for m in range((n-1).bit_length(),n):
        @lru_cache(None)
        def ok(j,s):
            if s==end:return True
            if j>m:return False
            v=[1<<i for i,r in enumerate(rows)
               if not s>>i&1 and r&s==r]
            return any(ok(j+1,s|sum(a)) for a in
                       combinations(v,min(len(v),comb(m,j))))
        if ok(0,0):return m
    raise AssertionError

def height(rows):
    h=[]
    for r in rows:
        h.append(1+max([h[i] for i in range(len(h)) if r>>i&1] or [0]))
    return max(h or [0])

M=7
G={m:table([comb(m,j) for j in range(m+1)],M) for m in range(M)}
for n in range(M+1):
    A,B,C={},{},{}
    count=0
    for p in all_orders(n):
        count+=1
        d,m,h=exact(p),rho(p),height(p)
        if n==0:
            assert d==m==h==0
            continue
        A.setdefault(m,set()).add(d)
        B.setdefault(h,set()).add(d)
        C.setdefault(h,set()).add(m)
    assert A=={m:set(range(m,G[m][n]+1)) for m in range(n) if n<=2**m}
    assert B=={h:set(range(max((n-1).bit_length(),h-1),F(n,h)+1))
               for h in range(1,n+1)}
    # R3 uses an independent formula for possible values of rho at fixed height.
    for h in range(1,n+1):
        if h==1:
            assert C[h]=={(n-1).bit_length()}
        else:
            possible=set()
            for m in range(h-1,n):
                t=m-1
                largest=sorted((comb(t,j) for j in range(t+1)),reverse=True)[:h-1]
                if 2**t-sum(largest)+h-1 < n <= 2**m:
                    possible.add(m)
            assert C[h]==possible
    print(n,count,sorted((m,sorted(scores)) for m,scores in A.items()),flush=True)
for h in range(1,41):
    assert table([140]*h,140)=={n:F(n,h) for n in range(h,141)}
print('OK')

def compressed(m):
    t={(0,0):0}
    s={1}
    for d in range(1,m+1):
        s.update([2**d,2**d-1,2**(d-1)+1])
    for j in range(m+1):
        u={}
        for (d,e),v in t.items():
            for a in s:
                if a>comb(m,j):continue
                b,z=step(e,a)
                key=d+b,z
                u[key]=min(u.get(key,v+a),v+a)
        t=u
    return {n:max(d for (d,e),v in t.items() if v<=n)
            for n in range(m+1,2**m+1)}

for m in range(11):
    assert compressed(m)==table([comb(m,j) for j in range(m+1)],2**m)
for m in range(101):
    e=extra=0
    for j in range(m+1):
        a=comb(m,j)
        b,e=step(e,a)
        extra+=b-(a-1).bit_length()
    assert extra==(0 if m==0 else 1 if m<=3 else 2 if m&(m-1)==0 else 0)
print('compressed OK')
for m in [*range(11),20,50,100]:
    cost=e=0
    for j in range(m+1):
        b,e=step(e,comb(m,j))
        cost+=b
    print('m, D_m, error',m,cost,cost-m)
