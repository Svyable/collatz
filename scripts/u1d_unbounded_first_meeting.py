#!/usr/bin/env python3
"""Exact bounded replay of the U1d unbounded first M2 witness family.

An infinite-family proof is written in research/scaleup/U1D.md; this script
only checks finitely many cases with arbitrary-precision integer arithmetic.
No model, cloud API, or external service is used.
"""
from __future__ import annotations
import argparse
import hashlib
import json


def T(n: int) -> int:
    if n <= 0:
        raise ValueError("positive Collatz inputs only")
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit(n: int, steps: int) -> int:
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    for _ in range(steps):
        n = T(n)
    return n


def v2(n: int) -> int:
    if n <= 0:
        raise ValueError("valuation requires a positive integer")
    return (n & -n).bit_length() - 1


def check(k: int) -> dict:
    if not 0 <= k <= 512:
        raise ValueError("k outside supported finite range")
    s = 12 * k + 11
    two_s = 2 ** s
    three_s = 3 ** s
    assert (2 * two_s - 1) % 9 == 0
    u = (2 * two_s - 1) // 9
    n = 4 * u - 1
    y = two_s - 1
    B = (3 ** (s - 1) - 1) // 8
    witness = 3 * B
    assert 3 ** (s - 1) - 1 == 8 * B
    assert u % 2 == B % 2 == 1
    assert n % 32 == 27
    assert v2(n + 1) == 2 and v2(9 * u - 1) == 1
    assert v2(3 * u - 1) == 2
    assert v2(three_s - 1) == 1
    assert v2(3 ** (s - 1) - 1) == 3
    assert orbit(n, 3) == y
    assert orbit(y, s + 4) == T(witness)
    assert orbit(n, s + 7) == T(witness)
    assert 9 * n == 8 * two_s - 13
    assert 8 * witness == three_s - 3
    assert witness > n
    return {
        "k": k, "s": s, "n": n, "y": y, "mprime": witness,
        "r": 2, "g": 1, "h": 2, "exit_g": 1, "twin_gm": 3,
        "left_steps": s + 7, "right_steps": 1,
        "ratio_floor": witness // n,
    }


def replay(k_max: int) -> dict:
    if not 0 <= k_max <= 512:
        raise ValueError("k-max must lie between 0 and 512")
    rows = [check(k) for k in range(k_max + 1)]
    assert rows[0]["n"] == 1819 and rows[0]["mprime"] == 22143
    if k_max >= 1:
        assert rows[1]["n"] == 7456539 and rows[1]["mprime"] == 11767897353
    assert all(a["ratio_floor"] < b["ratio_floor"]
               for a, b in zip(rows, rows[1:]))
    result = {
        "schema": "svyable.collatz.u1d-ballooning.v1",
        "kind": "finite-integer-replay-not-proof-of-infinity",
        "family": "s=12k+11,u=(2^(s+1)-1)/9,n=4u-1,mprime=(3^s-3)/8",
        "checked": len(rows),
        "first": rows[:min(5, len(rows))],
        "last": rows[-1],
        "infinite_proof": "research/scaleup/U1D.md (written, not Lean-certified)",
        "unresolved": "uniform termination of iterated F; cycles and divergence",
    }
    result["sha256"] = hashlib.sha256(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k-max", type=int, default=24)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    result = replay(args.k_max)
    if args.self_test:
        print("PASS:", result["checked"], "exact cases; infinite proof is separate")
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
