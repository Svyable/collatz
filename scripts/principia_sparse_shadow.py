#!/usr/bin/env python3
"""Replay two canonical rational-shadow rows using exact integers.

Usage: python3 scripts/principia_sparse_shadow.py /path/to/pinned/TriplingMersenneSupport.lean
Decoder verifies the canonical table SHA-256. The tests are not a substitute
for the universal symbolic proof or for an exhaustive Residual11 search.
"""
import sys
from pathlib import Path
from principia_gate_free import decode

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

def forward(B,x):
    for _ in range(B.bit_length()+1):
        if 0<x and 196609*x<=B:
            return True
        x=T(x)
    return False

def bank(B,Z):
    for d in range((B+1).bit_length()):
        u=(Z<<d)+1
        for h in range(1,(B+1).bit_length()):
            if u%3:
                break
            u//=3
            y=(u<<h)-1
            if 0<y and 196609*y<=B:
                return True
    return False

def main():
    rows=decode(Path(sys.argv[1]).read_text())
    assert pow(64,2187,19683)==1
    for row,base,expected in [
        (7869,142,(788527,497664,127741546,80621568)),
        (4431,241,(845871,497664,137031274,80621568)),
    ]:
        assert rows[row]==expected
        n,s,b,d=expected
        for t in range(3):
            h=base+2187*t
            U=64**h
            B=3584*U-406
            assert B>=b and (B-b)%d==0
            x=n+s*((B-b)//d)
            assert B==162*x+172 and 81*x+289==1792*U
            y=x
            for i in range(x.bit_length()):
                odd=i<4 or (i>=5 and (i-5)%3!=1)
                assert bool(y%2)==odd
                y=T(y)
                assert y>=x
            print(row,h,"source survives",x.bit_length(),"steps")
            if t==0:
                assert not any((forward(B,B),forward(B,9*B-1),
                                bank(B,B),bank(B,6*B-1)))
                k=(B-10)//144
                assert k%19683!=12374
                print("Base wallet/phase tests reject; full inverse search unresolved.")

if __name__=="__main__":
    main()
