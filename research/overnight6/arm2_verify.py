#!/usr/bin/env python3
"""Standalone exact checks for arm-2 words (stdlib only).
S-membership inputs are Lean-checked in Arm2.lean / G*.lean, not here."""
K = 1769481
def sim(w, x):
    trace = [x]
    for mv in w:
        if mv == 'D': x = 2 * x
        elif mv == 'H': assert x % 2 == 0; x //= 2
        elif mv == 'O': assert x % 2 == 1; x = (3 * x + 1) // 2
        elif mv == 'P': assert x % 3 == 2; x = (2 * x - 1) // 3
        trace.append(x)
    return x, trace
# j=24391 arm2 uniform word -> 9B-1
j, B, t = 24391, 112396906, 758679115
x, tr = sim('OHHPDDDDDPDPPDP', 4526 + 6561 * j)
assert x == 9 * B - 1 and x % 81 == 8 and (x + 1) // 9 == B
assert B < 8192 * t < K * B
print("j=24391 arm2 ->", x, "gate", B, "Kc/z", K * B / (8192 * t))
# validity of uniform arm2 word in j: exactly j = 7 mod 8
def valid(j):
    x = 4526 + 6561 * j
    for mv in 'OHHPDDDDDPDPPDP':
        if mv == 'D': x = 2 * x
        elif mv == 'H':
            if x % 2: return False
            x //= 2
        elif mv == 'O':
            if x % 2 == 0: return False
            x = (3 * x + 1) // 2
        elif mv == 'P':
            if x % 3 != 2: return False
            x = (2 * x - 1) // 3
    return x == 28601 + 41472 * j
for mod in [256, 1024, 8192]:
    res = [r for r in range(mod) if valid(r)]
    assert res == [r for r in range(mod) if r % 8 == 7], mod
    print("mod", mod, "valid residues", len(res), "all = 7 mod 8")
# arm1 word valid all j, -> B(j)
for j in range(512):
    x, _ = sim('DDPDDDDPD', 56 + 81 * j)
    assert x == 3178 + 4608 * j
print("arm1 word valid, j<512 checked (Lean: all j)")
# j=17587 arm2 gate c2
j, t = 17587, 547047499
x, tr = sim('OHOHOHHHHOHOHHHODDPDDPDDPD', 4526 + 6561 * j)
assert x == 48681370 and x % 144 == 10
assert x < 8192 * t < K * x
print("j=17587 arm2 ->", x, "Kc2/z", K * x / (8192 * t),
      "(S-membership Lean-checked: ray 0, t=338064)")
print("ALL OK")
