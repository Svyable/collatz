#!/usr/bin/env python3
"""Exact checker for the mod-32 paid-cut residual classification.

Shortcut Collatz step: T(n) = n/2 if n even, (3n+1)/2 if n odd.
Claim (symbolic in t, n = 32t + r, 0 <= r < 32):
  * r in {7,15,27,31}: T^k(n) = P_k t + Q_k with P_k > 32 and Q_k > r
    for every 1 <= k <= 5, hence T^k(n) > n (no strictly paid descent,
    and equality is also excluded) within five steps.
  * r not in {7,15,27,31}: some 1 <= k <= 5 has P_k < 32 and
    (32-P_k) t > Q_k - r for all admissible t (t >= 1 when r = 1, i.e.
    n > 1; t >= 0 otherwise), hence T^k(n) < n.
  * Borrow wall: T^j(2^m - 1) = 3^j 2^(m-j) - 1 for j < m, so the first
    m-1 iterates all exceed the start; no uniform bounded lookahead
    crosses the cut {m : m < n} for the whole obstructed family.

Modes:
  (default)   verify the claims exactly; exit 0 iff all hold.
  --falsify   run mutated/false claims through the same predicates and
              exit 0 iff every mutation is rejected (negative controls).
No bare asserts: checks raise explicitly, so `python3 -O` behaves the same.
"""
import sys

RESIDUAL = (7, 15, 27, 31)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def affine_prefix(r, steps=5):
    """[(P, Q)] with T^k(32t+r) = P t + Q for k = 0..steps.

    Parity must be t-independent at each step (P even before branching);
    raises ValueError if the residue does not determine the next step.
    """
    P, Q = 32, r
    rows = [(P, Q)]
    for _ in range(steps):
        if P % 2 != 0:
            raise ValueError(f"r={r}: parity not determined by residue")
        if Q % 2 == 0:
            P, Q = P // 2, Q // 2
        else:
            P, Q = 3 * P // 2, (3 * Q + 1) // 2
        rows.append((P, Q))
    return rows


def residual_ok(r):
    rows = affine_prefix(r)
    return all(P > 32 and Q > r for P, Q in rows[1:])


def descent_witness(r):
    """Smallest k in 1..5 with T^k(32t+r) < 32t+r for all admissible t."""
    t_min = 1 if r <= 1 else 0  # n = 32t + r > 1
    for k, (P, Q) in enumerate(affine_prefix(r)[1:], start=1):
        if P < 32 and (32 - P) * t_min > Q - r:
            return k
    return None


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def verify():
    # Symbolic classification, exact over all t.
    for r in range(32):
        if r in RESIDUAL:
            check(residual_ok(r), f"residual r={r} prefix not strictly above")
            check(descent_witness(r) is None, f"residual r={r} has descent")
        else:
            check(descent_witness(r) is not None, f"r={r} has no descent <=5")
    # Numeric replay against the actual step function (independent path).
    for n in range(2, 20000):
        vals = []
        x = n
        for _ in range(5):
            x = step(x)
            vals.append(x)
        if n % 32 in RESIDUAL:
            check(all(v > n for v in vals), f"n={n} residual iterate <= n")
        else:
            check(any(v < n for v in vals), f"n={n} no descent within 5")
    # Borrow wall: exact formula and strict excess for the 2^m - 1 family.
    for m in range(2, 40):
        n = 2**m - 1
        x = n
        for j in range(1, m):
            x = step(x)
            check(x == 3**j * 2 ** (m - j) - 1, f"m={m} j={j} formula")
            check(x > n, f"m={m} j={j} not above start")
    # Equality is unpaid: a crossing must be strict. n=1 is the boundary
    # falsifier for dropping n>1 (T(1)=2, T^2(1)=1: equality, no descent).
    check(step(step(1)) == 1, "T^2(1) != 1")
    check(descent_witness(1) == 2, "r=1 witness should be k=2 (needs t>=1)")
    print("PASS verify: residual {7,15,27,31} mod 32 strictly above for "
          "k=1..5; all other classes descend within 5 (n>1); "
          "2^m-1 borrow wall exact")


def falsify():
    # Mutation 1: enlarge/shrink the residual set -> classification breaks.
    for fake in [(7, 15, 27), (7, 15, 27, 31, 23), (7, 15, 31), (3, 7, 15, 27, 31)]:
        ok = all(
            residual_ok(r) if r in fake else descent_witness(r) is not None
            for r in range(32)
        )
        check(not ok, f"mutated residual set {fake} was accepted")
    # Mutation 2: allow equality as paid (<= instead of <) at n=1.
    check(not (step(step(1)) < 1), "equality at n=1 counted as descent")
    # Mutation 3: bounded borrow K=10 for the whole family.
    n = 2**12 - 1
    x, crossed = n, False
    for _ in range(10):
        x = step(x)
        crossed = crossed or x < n
    check(not crossed, "borrow-10 crossed for 2^12-1 (wall false)")
    # Mutation 4: five steps claimed enough for residual descent.
    for r in RESIDUAL:
        check(descent_witness(r) is None, f"r={r} descent within 5")
    print("PASS falsify: mutated residual sets, equality-as-paid, "
          "borrow-10 bound, and 5-step residual descent all rejected")


if __name__ == "__main__":
    if "--falsify" in sys.argv[1:]:
        falsify()
    else:
        verify()
