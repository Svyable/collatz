#!/usr/bin/env python3
"""Replay all committed rank-paid paths and exact residual exclusions.
Usage: python3 scripts/replay_principia_paths.py /path/to/pinned/TriplingMersenneSupport.lean
No graph-search trust is needed for replay. The hash-checked decoder
identifies the precise upstream row table. No convergence assumption.
"""
import json
import sys
from pathlib import Path
from principia_gate_free import decode

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

def orbit(x,n):
    yield x
    for _ in range(n):
        x=step(x)
        yield x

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

def residual(B):
    D=B.bit_length()
    cap=B//196609
    image={z for y in range(1,cap+1) for z in orbit(y,D)}
    a,b=(any(0<z<=cap for z in orbit(x,D)) for x in (B,9*B-1))
    c,d=(x in image for x in (B,9*B-1))
    accepted=((a or bank(B,B)) and (b or bank(B,6*B-1))) or (a and d) or (c and d)
    return not accepted and ((B-10)//144)%19683!=12374

def replay(cert,rows):
    B=cert["parent"]
    gates=set(cert["gates"])
    assert all(0<g<B and g%144==10 for g in gates)
    assert {w["parent"] for w in cert["witnesses"]}=={B}|gates
    for w in cert["witnesses"]:
        n,s,b,d=rows[w["row"]]
        t=w["cofactor"]
        x=n+s*t
        assert t>=0 and d>0 and x==w["source"]>0
        assert b+d*t==w["parent"] and w["parent"]%144==10
        assert min(orbit(x,x.bit_length()))>=x
    x=B
    used=set()
    for e in cert["edges"]:
        if e["kind"]=="meet":
            y=e["target"]
            assert list(orbit(x,e["left"]))[-1]==e["meeting"]
            assert list(orbit(y,e["right"]))[-1]==e["meeting"]
            x=y
        else:
            g=e["parent"]
            assert g in gates
            used.add(g)
            if e["kind"]=="up":
                assert x==g
                x=9*g-1
            else:
                assert e["kind"]=="down" and x==9*g-1
                x=g
    assert x==9*B-1 and used==gates
    assert residual(B)

def main():
    rows=decode(Path(sys.argv[1]).read_text())
    path=Path(__file__).resolve().parents[1]/"research/principia-paid-paths.json"
    data=json.loads(path.read_text())
    for cert in data["certificates"]:
        replay(cert,rows)
    assert len(data["certificates"])==23
    assert len({c["parent"] for c in data["certificates"]})==23
    print("23 distinct paid paths, sparse row witnesses, and residual exclusions replayed.")

if __name__=="__main__":
    main()
