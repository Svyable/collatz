#!/usr/bin/env python3
"""Exact CRT alignment replay against the certified atlas."""
from math import gcd
from pathlib import Path
import re
import json
M=12288
old=[27,31,39,63,91,103,111,123,127,159,175,199,219,231,255,283,295,303,319,327,367,379]
excluded=[283,795,2331,4891,6427,8475]
src=(Path(__file__).resolve().parents[1]/'Collatz/AffineAtlas.lean').read_text()
rows={int(r):tuple(map(int,(a,b,c,d,i,j))) for r,a,b,c,d,i,j in re.findall(
    r'⟨(\d+), ⟨(\d+), (\d+)⟩, ⟨(\d+), (\d+)⟩, (\d+), (\d+)⟩',src)}
assert len(rows)==34
def trace(a,b,k):
    for _ in range(k):
        assert b%2==0
        a,b=((3*a+1)//2,3*b//2) if a%2 else (a//2,b//2)
    return a,b
roots=[r for r in range(M) if r%384 in old and r%1536 not in rows and r not in excluded]
hits=[]
for r in roots:
    a,b=trace(r,M,6)
    for k,(c,d,e,f,j,l) in rows.items():
        g=gcd(b,1536)
        p,q=1536//g,b//g
        if (p,q)!=(8,81) or (a-k)%g or d*q>M*p:
            continue
        for u in range(p):
            if (a+b*u-k)%1536: continue
            v=(a+b*u-k)//1536
            if v<0: continue
            x,y=r+M*u,c+d*v
            if not 0<y<x: continue
            assert trace(x,M*p,6+j)==trace(y,d*q,l)==(e+f*v,f*q)
            hits.append([r,k,u,v,x,y])
hits.sort(key=lambda x:x[4])
assert hits==[[4347,895,0,3,4347,4127],[10567,1087,0,8,10567,10031],[4347,1087,1,13,16635,15791],[6471,895,2,25,31047,29471],[8443,319,2,27,33019,31343],[6471,1087,3,35,43335,41135],[10567,319,4,49,59719,56687],[4347,319,5,54,65787,62447],[8443,895,5,57,69883,66335],[8443,1087,6,67,82171,77999],[6471,319,7,76,92487,87791],[10567,895,7,79,96583,91679]]
assert len(roots)==426 and len(hits)==12
assert len({x[4] for x in hits})==12
print(json.dumps({'modulus':98304,'before':426*8,'excluded':len(hits),'after':426*8-len(hits),'hits':hits},indent=2))
