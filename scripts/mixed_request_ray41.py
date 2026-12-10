#!/usr/bin/env python3
"""Replay pinned row data and exact rank-paid witness. Input: upstream Lean source."""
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
def val(n,p):
    a=0
    while n%p==0: a+=1;n//=p
    return a
rows=[(val(n+1,2),val(n,3),val(s,2),val(s,3)) for n,s,k,d in rays]
counts=[sum(a>=min(L,c) and b>=min(L,d) for a,b,c,d in rows) for L in range(10)]
assert counts==[18822,11276,3783,393,13,8,5,3,2,1]
assert [i for i,(a,b,c,d) in enumerate(rows) if a>=c and b>=d]==[41]
assert rays[41]==(68607,41472,6776,4096)
print('compatible counts',counts)
def T(n): return (3*n+1)//2 if n%2 else n//2
def run(n,a):
    for _ in range(a): n=T(n)
    return n
K=196609
assert 9*K*2**24<=128*3**24 and 9*K<128*2**14
t=315329254138
n=68607+41472*t; B=975754+589824*t
u=(n+1)//2**14; v=n//3**24; y=2**24*v-1; m=(n-1)//2
assert n==2**14*u-1==3**24*v and (3**14*u)%4==1
assert all(run(n,i)>=n for i in range(n.bit_length()+1))
assert run(B,21)==u and run(9*B-1,10)==run(n,3)
assert run(n,16)==run(m,15) and run(y,25)==m
assert 0<K*u<=B and 0<K*y<=B
print('live witness',dict(t=t,n=n,B=B,u=u,y=y,cap=B//K))
for q in range(1,11):
    n=2**(54*q)-1
    assert (n-68607)%41472==0 and n>=68607
    assert all(run(n,i)>=n for i in range(n.bit_length()+1))
print('10 finite Mersenne row membership and survival checks passed')
