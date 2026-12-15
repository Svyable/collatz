#!/usr/bin/env python3
"""Replay the two-gate affine bridge and strict residual point.
Usage: python3 scripts/principia_paid_gates.py /path/to/pinned/TriplingMersenneSupport.lean
The decoder checks the SHA-256 of all canonical request rays. No universal
survival claim for the affine family is made.
"""
import sys
from pathlib import Path
from principia_gate_free import decode

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

def orbit(x,n):
    out=[x]
    for _ in range(n):
        out.append(T(out[-1]))
    return out

def survives(x):
    return min(orbit(x,x.bit_length()))>=x

def bank(B,Z):
    for d in range((B+1).bit_length()):
        u=(Z<<d)+1
        for h in range(1,(B+1).bit_length()):
            if u%3: break
            u//=3
            y=(u<<h)-1
            if 0<y and 196609*y<=B:
                return True
    return False

def main():
    rows=decode(Path(sys.argv[1]).read_text())
    assert rows[35]==(46575,41472,662410,589824)
    assert rows[87]==(138543,82944,1578106,944784)
    assert rows[88]==(138543,82944,4987594,2985984)
    count=[0,0,0]
    for t in range(10000):
        A=4201354+1289945088*t
        C=6302026+1934917632*t
        B=19917514+6115295232*t
        x=295407+90699264*t
        y=553263+169869312*t
        assert 0<A<C<B and A%144==C%144==B%144==10
        assert A==662410+589824*(6+2187*t)
        assert C==1578106+944784*(5+2048*t)
        assert B==4987594+2985984*(5+2048*t)
        assert x==46575+41472*(6+2187*t)
        assert y==138543+82944*(5+2048*t)
        assert orbit(B,11)[-1]==orbit(A,4)[-1]==787754+241864704*t
        assert orbit(9*A-1,13)[-1]==orbit(C,12)[-1]==1121627+344373768*t
        assert orbit(9*C-1,3)[-1]==orbit(9*B-1,11)[-1]==63808013+19591041024*t
        a,b=survives(x),survives(y)
        count[0]+=b;count[1]+=a;count[2]+=a and b
    assert count==[984,822,558]
    B=19917514
    D=B.bit_length()
    cap=B//196609
    # Exact full-horizon inverse test via all paid starts, not a beam.
    image=set()
    for y in range(1,cap+1):
        image.update(orbit(y,D))
    for x in (B,9*B-1):
        assert all(z>cap for z in orbit(x,D))
        assert x not in image
    assert not bank(B,B) and not bank(B,6*B-1)
    assert ((B-10)//144)%19683==535
    assert survives(295407) and survives(553263)
    print("Full forward / inverse / bank tests reject; Class11 congruence fails.")
    print("Sparse bridge source survivals (B,C source; A source; joint):",count)
    print("Strict residual witness:",B,"paid cap:",cap,"horizon:",D)

if __name__=="__main__":
    main()
