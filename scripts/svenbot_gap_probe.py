#!/usr/bin/env python3
"""A reproducible finite Collatz gap probe; never a proof of universal convergence.

Optionally ask an already-installed local Svenbot/Ollama model to PROPOSE
candidate lemmas. Only Lean, not model output, can certify the math.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from collections import Counter


def shortcut(n: int) -> int:
    if n <= 0:
        raise ValueError("positive integers only")
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def iterate(n: int, steps: int) -> int:
    if steps < 0:
        raise ValueError("negative iteration count")
    for _ in range(steps):
        n = shortcut(n)
    return n


def v2(n: int) -> int:
    if n <= 0:
        raise ValueError("2-adic valuation requires positive argument")
    return (n & -n).bit_length() - 1


def probe(r_max: int = 11, u_max: int = 299) -> dict:
    if not 2 <= r_max <= 20 or not 1 <= u_max <= 50000:
        raise ValueError("bounds outside supported finite domain")
    counts = Counter()
    first = None
    for r in range(1, r_max + 1):
        for u in range(1, u_max + 1, 2):
            n = 2 ** r * u - 1
            g = v2(3 ** r * u - 1)
            if g >= 2:
                m = (n - 1) // 2
                value = (3 ** r * u - 1) // 4
                assert iterate(n, r + 2) == iterate(m, r + 1) == value
                counts["g_ge_2_coalescence"] += 1
                continue
            if g != 1 or r < 2:
                continue
            h = v2(3 ** (r - 1) * u - 1)
            if h < 2:
                counts["h_lt_2_skipped"] += 1
                continue
            w = (3 ** (r - 1) * u - 1) // (2 ** h)
            assert w % 2 == 1
            k = (h - 2) // 2
            m = 3 ** (k + 1) * w
            endpoint = iterate(n, r + 1 + 2 * k)
            assert endpoint == 1 + 3 ** (k + 1) * 2 ** (h - 1 - 2 * k) * w
            if h % 2:
                assert iterate(n, r + 2 * k + 4) == shortcut(m)
                counts["odd_h_meetings"] += 1
            else:
                assert endpoint == 2 * m + 1
                lhs = iterate(n, r + 2 * k + 4)
                rhs = shortcut(m)
                assert lhs > rhs
                counts["even_h_naive_bridge_obstructions"] += 1
                if first is None:
                    first = dict(r=r, u=u, n=n, g=g, h=h,
                                 m=m, endpoint=endpoint, lhs=lhs, rhs=rhs)
    body = {
        "schema": "svyable.collatz-gap-probe.v1",
        "kind": "bounded-computation-not-proof",
        "bounds": {"r_max": r_max, "u_max": u_max, "odd_u_only": True},
        "counts": dict(sorted(counts.items())),
        "first_even_obstruction": first,
        "unresolved": [
            "uniform even-exit meeting to a strictly smaller origin",
            "all nontrivial cycles",
            "all divergent orbits",
        ],
    }
    body["sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return body


def self_test() -> None:
    result = probe()
    assert result["counts"] == {
        "g_ge_2_coalescence": 825,
        "odd_h_meetings": 258,
        "even_h_naive_bridge_obstructions": 492,
    }
    assert result["first_even_obstruction"] == {
        "r": 2, "u": 7, "n": 27, "g": 1, "h": 2,
        "m": 15, "endpoint": 31, "lhs": 107, "rhs": 23,
    }
    assert shortcut(1) == 2 and shortcut(2) == 1
    assert iterate(27, 3) == 31
    print("PASS: 1,575 checked symbolic instances; no universal proof claim")


def propose_with_svenbot(model: str, result: dict) -> None:
    if not model or any(ch.isspace() for ch in model):
        raise ValueError("supply an installed local model alias without whitespace")
    prompt = (
        "Research Collatz's shortcut map, T(n)=n/2 if even and "
        "(3n+1)/2 if odd. This is an UNSOLVED universal conjecture. "
        "Propose a precise even-valuation SECOND meeting identity leading to "
        "a strictly smaller origin. List assumptions and failure modes, "
        "test the obstruction at n=27, and attempt to disprove your claim. "
        "Do not label a bounded check as proof, and do not assume universal "
        "convergence. Exact local evidence: " + json.dumps(result, sort_keys=True)
    )
    # The user explicitly supplies the model. Svenbot talks only to the
    # locally running Ollama backend; no weight pull, no cloud fallback.
    subprocess.run(
        ["svenbot", "ask", "--backend", "ollama", "--model", model, prompt],
        check=True, timeout=120,
    )
    print("MODEL OUTPUT IS UNTRUSTED: require independent Lean certification.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--r-max", type=int, default=11)
    parser.add_argument("--u-max", type=int, default=299)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--svenbot-model",
                        help="opt in to ask an already-installed local Ollama model")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        result = probe(args.r_max, args.u_max)
        print(json.dumps(result, indent=2, sort_keys=True))
        if args.svenbot_model:
            propose_with_svenbot(args.svenbot_model, result)
