#!/usr/bin/env python3
"""Replay affine compositions against the actual certified atlas source."""
import pathlib
import re
import json
M = 12288
OLD = [27,31,39,63,91,103,111,123,127,159,175,199,219,231,255,283,295,303,319,327,367,379]
source = pathlib.Path(__file__).resolve().parents[1] / 'Collatz/AffineAtlas.lean'
rows = {int(r): tuple(map(int, (a,b,c,d,i,j))) for r,a,b,c,d,i,j in re.findall(
    r'⟨(\d+), ⟨(\d+), (\d+)⟩, ⟨(\d+), (\d+)⟩, (\d+), (\d+)⟩', source.read_text())}
assert len(rows) == 34

def step(z):
    a,b = z
    assert b % 2 == 0
    return ((3*a+1)//2,3*b//2) if a%2 else (a//2,b//2)
def trace(z,k):
    for _ in range(k):
        z = step(z)
    return z
def subst(z,u,v):
    a,b = z
    return a+b*u,b*v

roots = [r for r in range(M) if r%384 in OLD and r%1536 not in rows]
hits = []
for r in roots:
    a,b = trace((r,M),3)
    if b%1536 or a<r or a%1536 not in rows:
        continue
    k=a%1536
    x,y,c,d,i,j=rows[k]
    u,v=(a-k)//1536,b//1536
    z=subst((x,y),u,v)
    if not (0<z[0]<r and z[1]<=M):
        continue
    assert trace((k,1536),i)==trace((x,y),j)==(c,d)
    assert trace((r,M),3+i)==trace(z,j)==subst((c,d),u,v)
    hits.append([r,k,u,z[0]])
assert hits == [[283,319,0,239],[795,895,0,671],[2331,1087,1,1967],[4891,895,3,4127],[6427,1087,4,5423],[8475,319,6,7151]]
assert len(roots)==432 and len(hits)==6
print(json.dumps({'modulus':M,'before':len(roots),'removed':len(hits),'after':len(roots)-len(hits),'hits':hits},indent=2))
