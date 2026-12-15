#!/usr/bin/env python3
"""Recompute the 49 certificate witnesses from the vendored ray table
(computational search; the Lean files then check every claim).
Run from this directory. Writes certs.json."""
import re, json, math
mach=open('PaidMach.lean').read()
# rays chunks in order
chunks=re.findall(r'def raysChunk(\d+) : List \(Nat × Nat × Nat × Nat\) := \[(.*?)\n  \]', mach, re.S)
chunks.sort(key=lambda x:int(x[0]))
rays=[]
for _,body in chunks:
    rays += [tuple(map(int,m)) for m in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', body)]
print('rays',len(rays), 'chunks',len(chunks))
glue=open('PaidGlue.lean').read()
paid47=[int(x) for x in re.search(r'def Paid47 : List ℕ :=\s*\[(.*?)\]',glue,re.S).group(1).replace('\n',' ').split(',') if x.strip()]
print('paid47',len(paid47),len(set(paid47)))
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def survives(n):
    x=n
    for _ in range(n.bit_length()+1):  # log2 n +2 checks
        if 0<x<n: return False
        x=T(x)
    return True
def witness(c):
    for i,(n,s,b,d) in enumerate(rays):
        if c>=b and d>0 and (c-b)%d==0:
            t=(c-b)//d
            if survives(n+s*t): return i,(n,s,b,d),t
    return None
def forwardCheck(B,x):
    v=x
    for j in range(B.bit_length()+1): # log2 B +2 values j=0..log2B+1
        if 0<v and 196609*v<=B: return True
        v=T(v)
    return False
def bank(B,Z):
    H=(B+1).bit_length()  # log2(B+1)+1 values? range H where H=log2(B+1)+1 ; bit_length=log2+1 for B+1>0
    for dd in range(H):
        for h in range(H):
            p2,p3=2**dd,3**h
            u=(p2*Z+1)//p3; y=2**h*u-1
            if u>0 and y>0 and y+1==2**h*u and p3*u==p2*Z+1 and 196609*y<=B: return True
    return False
def paidReaches(B,v):
    for y in range(B//196609+1):
        x=y
        for j in range(32):
            if y>0 and 196609*y<=B and x==v: return True
            x=T(x)
    return False
def test4(B):
    fcB,fcHi=forwardCheck(B,B),forwardCheck(B,9*B-1)
    bkB,bkHi=bank(B,B),bank(B,6*B-1)
    sB,sHi=paidReaches(B,B),paidReaches(B,9*B-1)
    improved=(fcB or bkB) and (fcHi or bkHi)
    extended=improved or (fcB and sHi)
    return extended or (sB and sHi)
def covered_adj(j):
    return j%8==7 or j%16==5 or j%32 in(24,9) or j%64 in(0,1) or j%128 in(112,4,17) or j%256 in(16,100,246,241)
def covered_gf(j):
    return j%2048 in(1203,1095) or j%4096 in(2579,3763,3655) or j%8192 in(5571,7699,7123,2739,4019,6727,8007)
out=[]
for B in paid47:
    assert (B-3178)%4608==0, B
    j=(B-3178)//4608; B0=298+432*j
    wB,w0=witness(B),witness(B0)
    rec=dict(kind='paid',j=j,B=B,B0=B0,wB=wB,w0=w0,covered=covered_adj(j),
             fc=forwardCheck(B,B),bk=bank(B,B),paid=paidReaches(B,B),test4=test4(B),
             test4_div144=test4(B//144),class11=((B-10)//144)%19683)
    out.append(rec); print(rec['j'],B,'cov',rec['covered'],'wB',wB[0] if wB else None,wB[2] if wB else None,'w0',w0[0] if w0 else None,w0[2] if w0 else None,'fc/bk/paid/t4',rec['fc'],rec['bk'],rec['paid'],rec['test4'],'t4/144',rec['test4_div144'],'cls',rec['class11'])
for j in (17587,24391):
    B=10+144*(22+32*j); wB=witness(B)
    rec=dict(kind='gatefree',j=j,B=B,wB=wB,covered=covered_gf(j),
             fc=forwardCheck(B,B),bk=bank(B,B),paid=paidReaches(B,B),test4=test4(B),
             test4_div144=test4(B//144),class11=((B-10)//144)%19683)
    out.append(rec); print('GF',j,B,rec)
json.dump(out,open('certs.json','w'))
bad=[r for r in out if not r['covered'] or r['wB'] is None or r.get('w0',1) is None or r['fc'] or r['bk'] or r['paid'] or r['test4'] or r['class11']==12374]
print('BAD',bad)
