#!/usr/bin/env python3
"""Exact finite ordinary-component fingerprint census on canonical sparse parents."""
import re, sys, hashlib
from pathlib import Path
from collections import Counter
s=Path(sys.argv[1]).read_text()
assert hashlib.sha1(('blob '+str(len(s.encode()))+'\0').encode()+s.encode()).hexdigest()=='0108d682c73b9db1de9806e8955d80de09def9cc'
names=['sourceDeltas','sourceStrides','parentResiduals','indexStrides']
books=[]
for name in names:
    start=s.index('def '+name+' ')
    end=s.index('\ndef ',start+1)
    books.append([[int(v) for v in a.split(',')] if a else [] for a in re.findall(r'#\[([^\]]*)\]',s[start:end])])
chunks=re.findall(r'\((\d+),(\d+),"([A-Za-z0-9_-]+)"\)',s[s.index('def chunks'):s.index('private def digit')])
alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
rays=[(615,576,1,1),(12799,6912,948,512)]
for cnt,prev,st in chunks:
    n=int(prev)
    bits=sum(alphabet.index(ch)*64**i for i,ch in enumerate(st))
    def symbol(book):
        global bits
        p=0
        for row in book:
            q=2*p+(bits&1);bits>>=1
            if q<len(row): return row[q]
            p=q-len(row)
        raise ValueError('invalid Huffman symbol')
    for _ in range(int(cnt)):
        n+=symbol(books[0]); stride= symbol(books[1]); offset=symbol(books[2]); d=symbol(books[3])
        k=d*n//stride+offset
        rays.append((n,stride,k,d))
assert len(rays)==18822
digest=hashlib.sha256(''.join('\t'.join(map(str,r))+'\n' for r in rays).encode()).hexdigest()
assert digest=='43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5'
def T(n): return (3*n+1)//2 if n%2 else n//2
def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if 0<x<n: return False
    return True
parents=set()
for a,s,k,d in rays:
    for t in range(max(0,(10000-k)//d+1)):
        if live(a+s*t): parents.add(10+144*(k+d*t))
assert len(parents)==2387
parents=sorted(parents)
expected=[(0,0,2387,0),(4,0,2387,0),(8,0,2387,0),(16,2,2384,1),(32,244,2105,38)]
for L,diag,keys,collisions in expected:
    par={}
    def find(x):
        if x not in par: par[x]=x
        y=x
        while par[y]!=y: y=par[y]
        while par[x]!=x:
            z=par[x];par[x]=y;x=z
        return y
    def union(x,y):
        a,b=find(x),find(y)
        if a!=b: par[a]=b
    for B in parents:
        for x in (B,9*B-1):
            find(x)
            for _ in range(L):
                y=T(x);union(x,y);x=y
    seen={};d=0;dups=[]
    for B in parents:
        a,b=find(B),find(9*B-1)
        if a==b: d+=1;continue
        key=tuple(sorted((a,b)))
        if key in seen: dups.append((B,seen[key]))
        else: seen[key]=B
    assert (d,len(seen),len(dups))==(diag,keys,collisions)
    print(L,len(parents),d,len(seen),len(dups),dups[:5])
    if L==16: assert (7642,298) in dups
def run(n,a):
    for _ in range(a): n=T(n)
    return n
assert 298 in parents and 7642 in parents
assert run(7642,4)==run(9*298-1,12)==1433
assert run(9*7642-1,42)==run(298,4)==56
print('explicit crossed-arm collision: 7642 -> 298')
