#!/usr/bin/env python3
"""Replay exact pruned-table witnesses from the pinned upstream Lean source."""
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
pairs={(1936287,995328),(1435839,995328),(1100703,995328),(8074143,5971968),(25460763,17915904)}
removed=[i for i,(n,s,k,d) in enumerate(rays) if (n,s) in pairs]
assert removed==[15063,15064,15162,15163,15164,15280,15281,15282,17680,17681,18022]
def T(n): return (3*n+1)//2 if n%2 else n//2
def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if 0<x<n: return False
    return True
def affine(a,s,k):
    word=''
    for _ in range(k):
        assert s%2==0
        word+='O' if a%2 else 'E'
        a,s=T(a),3*s//2 if a%2 else s//2
    return a,s,word
for a,s,k,y,d in [(1936287,995328,12,1033853,531441),(1435839,995328,12,766646,531441),(1100703,995328,12,587705,531441),(8074143,5971968,13,6466609,4782969)]:
    assert affine(a,s,k)[:2]==(y,d) and 0<y<a and 0<d<=s
    assert a.bit_length()>=k
assert affine(25460763,17915904,4)[:2]==affine(23842543,16777216,15)[:2]
assert 0<23842543<25460763 and 0<16777216<=17915904
a,s,k,d=rays[18022]
assert (a,s,k,d)==(25460763,17915904,107291448,75497472)
live_count=0
strict=[]
for t in range(500):
    n=a+s*t
    if not live(n): continue
    live_count+=1
    K=k+d*t
    other=[i for i,(x,y,p,q) in enumerate(rays)
           if i not in removed and K>=p and (K-p)%q==0 and live(x+y*((K-p)//q))]
    if not other: strict.append((t,n,K,10+144*K))
assert live_count==130 and len(strict)==115
assert strict[0]==(0,25460763,107291448,15449968522)
print('rows retained:',len(rays)-len(removed),'removed indices:',removed)
print('mixed row live count / strict sparse losses:',live_count,len(strict))
print('first strict witnesses:',strict[:5])
