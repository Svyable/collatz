"""Exact replay of two valuation-49 Residual11 witnesses at a pinned revision.

Run with the upstream checkout root as the sole argument. This is a translation
of the pinned tests, not a Lean build of the upstream theorem.
"""
import hashlib
from pathlib import Path
import sys

PIN_FILES = {
    'TriplingMersenneSupport': '7a38fe01c706f71aa052520392757952043e893a6132092bf551352b34e19a38',
    'TriplingOriginalSymmetricResidual': '0d4836903ed5cb340d26c7fc3c6dd8c9286e8d3b6a02bb244b57682532e44935',
    'TriplingResistantTwoBlockNative': '19dcffa563623ae8a3f8e3c66dd5a129a4000680db31360b9475a1c6423477ab',
    'TriplingFullHorizonResidual': '49ec69a8f219554ed155b393dbcc0d04958757a500b13a8f93bfb8c9bded45f8',
    'OneFamilyStepBridge': '02501ac11c6684e86f6458730d0a98ba3cb871ec5d6d50e16f3a147bf6f35867',
}
root = Path(sys.argv[1]) / "Collatz/Community/Ledger"
for name, digest in PIN_FILES.items():
    assert hashlib.sha256((root / (name + ".lean")).read_bytes()).hexdigest() == digest, name
our_replay = Path(__file__).resolve().parent.parent / "profile-dyadic-seam"
sys.path.insert(0, str(our_replay))
sys.argv[1] = str(root / "TriplingMersenneSupport.lean")
from replay import rays, T, live  # noqa: E402

PRICE = 196609

def forward(z, clock, limit):
    for i in range(clock + 1):
        if 0 < z <= limit:
            return i, z
        z = T(z)
    return None

def bank(z, width, limit):
    for d in range(width):
        numerator = (z << d) + 1
        for h in range(width):
            q, r = divmod(numerator, 3**h)
            if r == 0 and q > 0 and 0 < (q << h) - 1 <= limit:
                return d, h, (q << h) - 1
    return None

def inverses(x):
    yield 2*x
    if x % 3 == 2:
        y = (2*x-1)//3
        assert T(y) == x
        yield y

def bounded_inverse(z, clock, limit, breadth=False):
    # x+1 is multiplied by at least 2/3 per inverse edge.
    # After pruning we have ruled out every continuation of <= remaining edges.
    frontier = [z]
    visited = set()
    stack = [(z, clock)]
    count = 0
    power3 = [3**i for i in range(clock+1)]
    def impossible(x, d):
        return ((x+1) << d) > (limit+1)*power3[d]
    if breadth:
        for d in range(clock,-1,-1):
            new = set()
            for x in frontier:
                count += 1
                if 0 < x <= limit:
                    return x, count
                if d and not impossible(x,d) and x not in visited:
                    visited.add(x)
                    new.update(inverses(x))
            frontier = new
        return None, count
    while stack:
        x,d = stack.pop()
        count += 1
        if 0 < x <= limit:
            return x,count
        if not d or impossible(x,d) or x % 3 == 0 or (x,d) in visited:
            continue
        visited.add((x,d))
        stack.extend((u,d-1) for u in inverses(x))
    return None,count

def check(q):
    k = 2**49*q
    b = 10+144*k
    assert q % 2 and k % 19683 == 12996 != 12374
    s, v, p, d = rays[18551]
    assert (s,v,p,d) == (62348415,35831808,44386714,25509168)
    cofactor, rem = divmod(b-p,d)
    assert not rem and live(s+v*cofactor)
    clock = b.bit_length()
    limit = b // PRICE
    z = 9*b-1
    left = forward(b, clock, limit)
    assert left is not None
    assert forward(z, clock, limit) is None
    assert bank(6*b-1, (b+1).bit_length(), limit) is None
    hit, dfs = bounded_inverse(z, clock, limit)
    hit2, bfs = bounded_inverse(z, clock, limit, breadth=True)
    assert hit is None and hit2 is None
    # Right misses forward and bank, so improved=false. The inverse miss at
    # the maximum clock also rules out shortAncestor, pairSearch, and fullPair.
    print(f"q={q} parent={b} clock={clock} left_forward={left[0]} right_dfs={dfs} right_bfs={bfs}")

if __name__ == "__main__":
    check(1094571)
    check(15511377303)

