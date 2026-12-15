#!/usr/bin/env python3
"""Reproduce the sparse-transfer falsification and gate-free search.
Usage: python3 scripts/principia_gate_free.py /path/to/TriplingMersenneSupport.lean
Input must be from the pinned Principia PR #8 head; decoded TSV hash is checked.
Only Python's standard library is needed. No sampled Collatz convergence is
used to prove the affine identities; sparse membership is pointwise finite.
"""
import argparse
import hashlib
import math
import re
from pathlib import Path

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
DIGEST = "43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5"
ADJACENT = [(7,8),(5,16),(24,32),(9,32),(0,64),(1,64),(112,128),
            (4,128),(17,128),(16,256),(100,256),(246,256),(241,256)]
DIRECT = [(1203,2048),(1095,2048),(2579,4096),(3763,4096),(3655,4096),
          (5571,8192),(7699,8192),(7123,8192),(2739,8192),(4019,8192),
          (6727,8192),(8007,8192)]

def decode(src):
    books = []
    for name in ("sourceDeltas","sourceStrides","parentResiduals","indexStrides"):
        block = src.split(f"def {name} : Codebook := [",1)[1].split("\ndef ",1)[0]
        books.append([[int(x) for x in row.split(",")] if row else []
                      for row in re.findall(r"#\[([^\]]*)\]",block)])
    block = src.split("def chunks :",1)[1].split("private def digit",1)[0]
    chunks = re.findall(r'\((\d+),\s*(\d+),\s*"([^"]+)"\)',block)
    rows = [(615,576,154,144),(12799,6912,136522,73728)]
    for count, prev, packed in chunks:
        bits = sum(ALPHABET.index(c) << (6*i) for i,c in enumerate(packed))
        n = int(prev)
        def symbol(book):
            nonlocal bits
            code = 0
            for row in book:
                code = 2*code + bits%2
                bits //= 2
                if code < len(row):
                    return row[code]
                code -= len(row)
            raise ValueError("invalid Huffman code")
        for _ in range(int(count)):
            n += symbol(books[0])
            s, offset, d = (symbol(b) for b in books[1:])
            k = d*n//s + offset
            assert n >= 0 and k >= 0 and s > 0 and d > 0
            rows.append((n,s,10+144*k,144*d))
        assert bits == 0
    assert len(rows) == 18822
    tsv = "".join(f"{n}\t{s}\t{(b-10)//144}\t{d//144}\n" for n,s,b,d in rows)
    assert hashlib.sha256(tsv.encode()).hexdigest() == DIGEST
    return rows

def orbit(n):
    out = [n]
    for _ in range(n.bit_length()):
        x = out[-1]
        out.append((3*x+1)//2 if x%2 else x//2)
    return out

def survives(n):
    return not any(0 < x < n for x in orbit(n))

def matches(rows,c):
    out = []
    for i,(n,s,b,d) in enumerate(rows):
        if c >= b and (c-b)%d == 0:
            t = (c-b)//d
            src = n+s*t
            out.append((i,t,src,min(orbit(src)),survives(src)))
    return out

def sparse_family(rows,base,stride,limit):
    hits = set()
    for n,s,b,d in rows:
        g = math.gcd(stride,d)
        if (base-b)%g:
            continue
        # Solve b + d*t = base + stride*j; t >= 0, j >= 0.
        mod = stride//g
        t = ((base-b)//g * pow(d//g,-1,mod))%mod if mod>1 else 0
        if b+d*t < base:
            t += ((base-b-d*t+d*mod-1)//(d*mod))*mod
        while b+d*t < base+stride*limit:
            j = (b+d*t-base)//stride
            if j not in hits and survives(n+s*t):
                hits.add(j)
            t += mod
    return hits

def prefix(a,b):
    out = [(a,b)]
    while b%2 == 0:
        a,b = ((3*a+1)//2,3*b//2) if a%2 else (a//2,b//2)
        out.append((a,b))
    return out

def direct_search(depth):
    frontier = [0]
    hits = []
    for d in range(depth+1):
        nxt = []
        for p in frontier:
            for r in ([p] if d==0 else [p,p+2**(d-1)]):
                m = 2**d
                left = prefix(3178+4608*r,4608*m)
                right = prefix(28601+41472*r,41472*m)
                pairs = [(i,j,x) for i,x in enumerate(left)
                         for j,y in enumerate(right) if x==y]
                if pairs:
                    i,j,x = min(pairs,key=lambda h:h[0]+h[1])
                    hits.append((r,m,i,j,x))
                else:
                    nxt.append(r)
        frontier = nxt
    return hits,frontier

def covered(j,rays):
    return any(j%m == r for r,m in rays)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    args = ap.parse_args()
    rows = decode(args.source.read_text())
    big = matches(rows,2952298)
    small = matches(rows,276778)
    assert len(big)==2 and [h for h in big if h[-1]]==[(1724,0,738075,738075,True)]
    assert small==[(0,1921,1107111,124691,False)]
    print("Counterexample j=640:",big,small)
    a = sparse_family(rows,3178,4608,100000)
    b = sparse_family(rows,298,432,100000)
    good,bad = a&b,a-b
    assert (len(a),len(b),len(good),len(bad))==(1842,17191,340,1502)
    assert (sum(covered(j,ADJACENT) for j in good),
            sum(covered(j,ADJACENT) for j in bad))==(40,230)
    hits,remaining = direct_search(13)
    assert [(r,m) for r,m,*_ in hits] == DIRECT
    assert len(remaining)==8192-21
    direct_sparse = sorted(j for j in a if covered(j,DIRECT))
    assert direct_sparse==[17587,24391]
    print("Sparse transfer:",len(a),len(b),len(good),len(bad))
    print("Gate-free rays:",hits)
    print("Gate-free sparse examples:",direct_sparse)
    print("Residual11 membership not evaluated.")

if __name__ == "__main__":
    main()
