#!/usr/bin/env python3
"""Finite controls for the paid-path mechanism (Mechanism.lean).

Independent brute-force model: connectivity (BFS on the undirected
orbit+paid graph) versus separating labels (enumeration of all
2^n labelings), threshold minimax, and the strict-vs-<= boundary.
Positive, negative (falsifier), and boundary controls included.
Explicit raises only, so the checks survive `python3 -O`.
"""
import itertools
import random
import sys


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def components(n, edges):
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    return [find(i) for i in range(n)]


def separating_label_exists(n, edges, x, y):
    """Brute force: an invariant label respecting every edge, x != y."""
    for bits in itertools.product([0, 1], repeat=n):
        if bits[x] == bits[y]:
            continue
        if all(bits[a] == bits[b] for a, b in edges):
            return True
    return False


def paid_edges(gates, t, strict=True):
    """gates: list of (cost, a, b). Paid iff cost < t (strict) / <= t."""
    if strict:
        return [(a, b) for cost, a, b in gates if cost < t]
    return [(a, b) for cost, a, b in gates if cost <= t]


def connected(n, orbit, gates, t, x, y, strict=True):
    comp = components(n, orbit + paid_edges(gates, t, strict))
    return comp[x] == comp[y]


def main():
    rng = random.Random(20261212)
    trials = 0
    # Positive/negative: connectivity iff no separating label, all pairs.
    for _ in range(300):
        n = rng.randint(2, 8)
        step = [rng.randrange(n) for _ in range(n)]
        orbit = [(i, step[i]) for i in range(n)]
        gates = [(rng.randint(0, 5), rng.randrange(n), rng.randrange(n))
                 for _ in range(rng.randint(0, 6))]
        t = rng.randint(0, 6)
        edges = orbit + paid_edges(gates, t)
        comp = components(n, edges)
        for x in range(n):
            for y in range(n):
                conn = comp[x] == comp[y]
                sep = separating_label_exists(n, edges, x, y)
                check(conn == (not sep),
                      f"connectivity/cut mismatch n={n} x={x} y={y}")
                trials += 1
    print(f"connectivity-iff-cut: {trials} pairs OK")

    # Threshold minimax: cheapest connecting threshold = first
    # threshold with no separating cut; cheaper thresholds all cut.
    minimax = 0
    for _ in range(300):
        n = rng.randint(2, 8)
        step = [rng.randrange(n) for _ in range(n)]
        orbit = [(i, step[i]) for i in range(n)]
        gates = [(rng.randint(0, 6), rng.randrange(n), rng.randrange(n))
                 for _ in range(rng.randint(0, 7))]
        x, y = rng.randrange(n), rng.randrange(n)
        thresholds = range(0, 10)
        conn_at = [t for t in thresholds
                   if connected(n, orbit, gates, t, x, y)]
        if not conn_at:
            # Never connects: cut exists at every threshold.
            for t in thresholds:
                edges = orbit + paid_edges(gates, t)
                check(separating_label_exists(n, edges, x, y),
                      "unconnected but no cut")
            continue
        t_star = min(conn_at)
        for s in thresholds:
            if s < t_star:
                edges = orbit + paid_edges(gates, s)
                check(separating_label_exists(n, edges, x, y),
                      f"cheaper threshold {s} < {t_star} has no cut")
                check(not connected(n, orbit, gates, s, x, y),
                      "cheaper threshold connects")
        edges = orbit + paid_edges(gates, t_star)
        check(not separating_label_exists(n, edges, x, y),
              "cheapest threshold still has a cut")
        # Monotonicity above the cheapest threshold.
        for t in thresholds:
            if t >= t_star:
                check(connected(n, orbit, gates, t, x, y),
                      "connectivity not monotone")
        minimax += 1
    print(f"threshold minimax: {minimax} connecting instances OK")

    # Boundary control: a gate costing exactly t is unpaid at t,
    # paid at t+1. Crossing at exactly the parent rank buys nothing.
    n, orbit, gates = 2, [(0, 0), (1, 1)], [(5, 0, 1)]
    check(not connected(n, orbit, gates, 5, 0, 1),
          "cost == threshold must be unpaid (strict)")
    check(connected(n, orbit, gates, 6, 0, 1),
          "cost == threshold - 1 must be paid")
    check(connected(n, orbit, gates, 5, 0, 1, strict=False),
          "<= model would (wrongly) pay the boundary gate")
    print("strict boundary: cost==t unpaid, cost<t paid OK")

    # Falsifier control (le_threshold_not_eliminable model):
    # admitted parent 1, rank 0, target 8, identity step, label n==1.
    # <= local premise includes its own conclusion; global fails;
    # strict premise is vacuous yet conclusion still fails.
    label = lambda v: v == 1  # noqa: E731
    check(label(1) != label(8), "global comparison must fail in model")
    check(not (0 < 0), "strict premise must be vacuous in model")
    print("<= countermodel: local<= trivial, global false, strict "
          "premise vacuous OK")

    # Negative control: the checker itself must reject a false claim.
    rejected = False
    try:
        check(connected(2, [(0, 0), (1, 1)], [], 10, 0, 1),
              "deliberately false connectivity claim")
    except SystemExit:
        rejected = True
    check(rejected, "checker failed to reject a false claim")
    print("negative control: false claim rejected OK")

    # Adjacent meeting spot-check (uniform identity is Lean-proved;
    # this only guards the constants against transcription drift).
    def collatz_step(v):
        return v // 2 if v % 2 == 0 else (3 * v + 1) // 2

    for j in [0, 1, 2, 17, 1000, 123456]:
        v = 3178 + 4608 * j
        for _ in range(5):
            v = collatz_step(v)
        check(v == 298 + 432 * j, f"adjacent meeting drift at j={j}")
    print("adjacent meeting constants: spot-check OK")
    print("PAID-PATH-MECHANISM CHECK OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
