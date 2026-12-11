"""Replay seam routing, sparse incidence and full deep-ray exclusion."""
from pathlib import Path
from collections import Counter
import re
import sys
from math import gcd

N = 100_000
WALLET = 196_609
ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
TEXT = Path(sys.argv[1]).read_text()
names = "sourceDeltas sourceStrides parentResiduals indexStrides".split()
books = []
for name in names:
    body = TEXT.split(f"def {name} : Codebook := [", 1)[1].split("\ndef ", 1)[0]
    books.append([[int(x) for x in m.split(",")] if m else []
                  for m in re.findall(r"#\[([^\]]*)\]", body)])
packed = TEXT.split("def chunks :", 1)[1].split("private def digit", 1)[0]
rays = [(615, 576, 154, 144), (12799, 6912, 136522, 73728)]
for num, prev, payload in re.findall(r'\((\d+),\s*(\d+),\s*"([^"]+)"\)', packed):
    digit = [ALPHABET.index(c) for c in payload]
    j, y = 0, int(prev)

    def read(book):
        global j
        x = 0
        for row in book:
            x = 2*x + ((digit[j//6] >> (j % 6)) & 1)
            j += 1
            if x < len(row):
                return row[x]
            x -= len(row)
        raise AssertionError("invalid Huffman code")

    for _ in range(int(num)):
        y += read(books[0])
        d, o, e = [read(book) for book in books[1:]]
        rays.append((y, d, 10 + 144*(e*y//d + o), 144*e))
    assert not any(digit[j//6+1:])
    assert j//6 == len(digit) or digit[j//6] >> (j % 6) == 0

assert len(rays) == 18_822
assert rays[18551] == (62348415, 35831808, 44386714, 25509168)

def T(x):
    return (3*x+1)//2 if x % 2 else x//2

def reduced_ray(row, A):
    """All compatible positive q values start at q and advance by period."""
    s, v, b, d = row
    residue, g = b-10, gcd(d, A)
    if residue % g:
        return None
    period = d//g
    q = (pow(A//g, -1, period)*(residue//g)) % period if period > 1 else 0
    low = max(1, (residue+A-1)//A)
    q += period*max(0, (low-q+period-1)//period)
    k, u = divmod(A*q-residue, d)
    assert k >= 0 and u == 0
    return q, period, s+v*k, v*(A//g)

def live(x):
    y = x
    for _ in range(x.bit_length()):
        y = T(y)
        if 0 < y < x:
            return False
    return True

def wallet(y, b):
    for i in range(513):
        if WALLET*y <= b:
            return i
        y = T(y)
    raise AssertionError("out of clock budget")

def checks():
    A = 144*2**16
    visits, live_visits, S = 0, 0, set()
    for row in rays:
        data = reduced_ray(row,A)
        if data is None:
            continue
        q, m, y, d = data
        for t, z in enumerate(range(q,N+1,m)):
            visits += 1
            if live(y+d*t):
                live_visits += 1
                S.add(z)
    assert (visits, live_visits, len(S)) == (104243, 694, 694)
    total, sparse = Counter(), Counter()
    for q in range(1,N+1):
        b = 10 + A*q
        x,y = b, 9*b-1
        for _ in range(20):
            x,y = T(x),T(y)
        assert (x,y) == (2+3**11*q,2+3**13*q)
        assert min(x,y)*WALLET>b
        h = max(wallet(x,b),wallet(y,b))
        total[h] += 1
        if q in S:
            sparse[h] += 1
    assert max(total) == 393 and max(sparse) == 250
    print("100,000 exact wallets; all 694 pinned sparse parents paid within 250 post-seam steps")

    # Each compatible source is y+d*t. Parity and affine slope are exact
    # for all t until the increment would be odd.
    compatible, max_clock, leaves = 0, 0, []
    for i, row in enumerate(rays):
        data = reduced_ray(row, 144*2**50)
        if data is None:
            continue
        compatible += 1
        _,_,y,d = data
        x, gain = y,d
        for h in range(1,y.bit_length()+1):
            assert gain % 2 == 0, "cannot claim a common parity"
            gain = gain*3//2 if x % 2 else gain//2
            x = T(x)
            if 0 < x < y and gain <= d:
                max_clock = max(max_clock,h)
                z, rem = divmod(d, 2**h)
                assert rem == 0
                leaves.append((i,y,z,h))
                break
        else:
            raise AssertionError("ray is not excluded")
    assert (compatible,max_clock) == (317,64)
    spec = Path(__file__).with_name("ProfileDyadicSeam.lean").read_text()
    lean_rows = [tuple(map(int, m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", spec)]
    assert lean_rows == leaves
    print("317 compatible ray families excluded, all other rays incompatible with k=0 mod 2^50")

    # Sharpness in S, not a claim about Residual11.
    q = 1_094_571
    b = 10 + 144*2**49*q
    s,v,c,d = rays[18551]
    t, rem = divmod(b-c,d)
    assert rem == 0 and t == 3_478_403_210_138_013
    assert live(s+v*t)
    print("2^49 is not enough: pinned ray 18551 supplies a live source")

if __name__ == "__main__":
    checks()
