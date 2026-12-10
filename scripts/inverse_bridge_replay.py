# Inverse Bridge Contraction — exact replay (65,536 cases).
# Source: Svyable/postprint, branch research/collatz-g2-frontier-20261209,
# commit dd15214, research/collatz-inverse-bridge-contraction-20261210.md.
# Python 3, standard library only. Verbatim from the note.
# Observed: direct_even=16384, even_reduce=16384, direct_odd=16384,
# odd_reduce=14336, nondecrease=2048, total=65536.
# (96.875% meet or strictly reduce, 3.125% surviving — on the tested
# progression in z = 26 mod 27 only; the symbolic identities in
# Collatz/Scaleup/InverseBridge.lean prove the infinite subclasses.)
from collections import Counter

def T(x): return (3*x+1)//2 if x&1 else x//2
def it(x,k):
    for _ in range(k): x=T(x)
    return x
def v2(x): return (x&-x).bit_length()-1

c=Counter()
for j in range(65536):
    z=26+27*j; w=(8*z-1)//9
    assert (8*z-1)%9==0 and 0<w<z and w%3==2 and w%2==1
    assert it(w,2)==2*z+1 and it(6*w+1,3)==6*z+1
    if z%4==2:
        assert it(z,2)==it(2*z+1,3)
        c['direct_even']+=1
    elif z%4==0:
        t=z//4
        assert t%3==2 and 0<t<z
        assert it(z,2)==t and it(2*z+1,2)==6*t+1
        c['even_reduce']+=1
    else:
        r=v2(z+1); u=(z+1)//2**r; g=v2(3**r*u-1)
        if g==1:
            assert it(z,r+2)==it(2*z+1,r+3)
            c['direct_odd']+=1
        else:
            t=(3**r*u-1)//4
            assert t%3==2 and it(z,r+2)==t and it(2*z+1,r+2)==6*t+1
            if r<=3: assert t<z
            else: assert t>z
            c['odd_reduce' if t<z else 'nondecrease']+=1
print(c,sum(c.values()))
