#!/usr/bin/env python3
"""Exact targeted replay for kill-ledger batch 2: items 2, 17, 82.
Stacked on batch 1 (PR #46) / PR #41. Only pinned instances are checked.
All arithmetic is exact integer arithmetic.
"""


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def it(x, k):
    for _ in range(k):
        x = T(x)
    return x


def E(x):
    return 2 * x


def O(x):
    assert x % 3 == 2, f"O illegal at {x}"
    return (2 * x - 1) // 3


def apply_word(x, w):
    for ch in w:
        x = E(x) if ch == 'E' else O(x)
    return x


def live(r, u):
    return r >= 2 and u % 2 == 1 and (3**r * u) % 4 == 3


def p_of(r, u):
    return T((3**r * u - 1) // 2)


def reverse_word(m, p):
    """Letter template from p to m if m's T-orbit hits p, else None.
    Terminates: a repeated value before p closes a p-free cycle."""
    path, x, seen = [], m, set()
    while x != p:
        assert x not in seen, "orbit cycled without hitting p (handled by caller)"
        seen.add(x)
        path.append(x)
        x = T(x)
    return ''.join('E' if v % 2 == 0 else 'O' for v in reversed(path))


def hits_p(m, p):
    x, seen = m, set()
    while x != p and x not in seen:
        seen.add(x)
        x = T(x)
    return x == p


def fresh(w):
    i = 0
    while i < len(w) and w[i] == 'E':
        i += 1
    return i >= 2 and i % 2 == 0 and i < len(w) and w[i] == 'O'


def winning_templates(r, u):
    n = 2**r * u - 1
    p = p_of(r, u)
    W = set()
    for m in range(1, n):
        if hits_p(m, p):
            w = reverse_word(m, p)
            if fresh(w):
                W.add(w)
    return n, p, W


# ---------------------------------------------------------------- item 2
# Same selector key (r, u mod 3) = (3, 0); both winnable; W sets disjoint.
for (r, u) in [(3, 9), (3, 45), (3, 57)]:
    assert live(r, u) and u % 3 == 0
n1, p1, W1 = winning_templates(3, 9)
n2, p2, W2 = winning_templates(3, 57)
assert (n1, p1) == (71, 182) and W1 == {'EEOOOOOO'}
assert apply_word(p1, 'EEOOOOOO') == 63 and it(63, 8) == p1 and 63 < n1
assert len(W2) == 149 and 'EEOOOOOO' not in W2 and not (W1 & W2)
witness2 = sorted(W2)[0]
m2 = apply_word(p2, witness2)
assert 0 < m2 < n2 and it(m2, len(witness2)) == p2
print(f"item2: (3,9) W={{EEOOOOOO}}; (3,57) |W|=149, disjoint; witness {witness2} -> {m2} < {n2}")

# ---------------------------------------------------------------- item 17
# One E-block after seed at n=239: O^a E^b O^c loses for all a,b,c.
n, q = 239, 2429
assert live(4, 15) and O(E(E(911))) == q
assert (q + 1) == 2 * 3**5 * 5  # leading O^a legal iff a <= 5
xs = [q]
for _ in range(5):
    xs.append(O(xs[-1]))
assert xs == [2429, 1619, 1079, 719, 479, 319] and all(x > n for x in xs)
assert xs[-1] % 3 != 2  # a=6 illegal


def least_b(x, c):
    mod = 3**c
    for b in range(2 * 3 ** (c - 1)):
        if (pow(2, b, mod) * x) % mod == mod - 1:
            return b
    return None


expected_b = {
    0: [0, 0, 0, 0, 0, 162, 648],
    1: [0, 0, 0, 0, 108, 432, 432],
    2: [0, 0, 0, 18, 126, 288, 288],
    3: [0, 0, 12, 30, 138, 462, 948],
    4: [0, 2, 2, 38, 92, 416, 416],
    5: [1, 1, 13, 31, 85, 247, 247],
}
for a, xa in enumerate(xs):
    for c in range(1, 8):
        b = least_b(xa, c)
        assert b == expected_b[a][c - 1], (a, c, b)
        # win (m<n) iff (2^b x_a + 1) * 2^c <= n * 3^c; least b loses => all b lose
        assert (2**b * xa + 1) * 2**c > n * 3**c, (a, c)
# c >= 8: a win would force m+1 >= 2^c >= 256 > 239.
assert 2**8 > n
# Two E-blocks after the seed do win (from q): O^5 E O^2 E O^3 -> 167.
after_seed = 'O' * 5 + 'E' + 'O' * 2 + 'E' + 'O' * 3
assert apply_word(q, after_seed) == 167 and it(167, 15) == 911
print("item17: O^aE^bO^c loses for a<=5, c<=7 (least-b table) and c>=8 (2^c bound);"
      " two-block witness reaches 167")

# ---------------------------------------------------------------- item 82
# In-repo arithmetic for the j=640 regression. Table-dependent sparse/residual
# flags are NOT re-derived here: they come from the pinned-input decoder
# scripts/principia_residual_gate_witnesses.cjs (rays hash asserted there).
j = 640
k, k0 = 22 + 32 * j, 2 + 3 * j
B, B0 = 10 + 144 * k, 10 + 144 * k0
assert (k, B, k0, B0) == (20502, 2952298, 1922, 276778)
assert (B, B0) == (3178 + 4608 * j, 298 + 432 * j)
# Adjacent arms meet in six steps each.
x = 4525 + 6561 * j
assert it(x, 6) == 1773380 and it(x + 1, 6) == 1773380
# Named request sources: horizons/drops (first drop = first iterate < source).
assert all(it(738075, h) >= 738075 for h in range(1, 21))  # no drop in 20 steps
assert it(1107111, 13) == 886690 and all(it(1107111, h) > 1107111 for h in range(1, 13))
assert it(11809191, 10) == 8407130 and all(it(11809191, h) > 11809191 for h in range(1, 10))
print("item82: j=640 arithmetic replays (meeting 1773380; sources 738075/1107111/11809191);"
      " sparse/residual flags via pinned decoder (rays hash 43684ded...), see ledger")

print("batch-2 replay OK")
