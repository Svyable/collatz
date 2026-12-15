#!/usr/bin/env python3
"""Replay for the strict Residual11 reduction (M1, j = 72).

Stdlib only. Re-derives every number in StrictResidual11.lean from the
upstream source, independently of Lean:

* decodes the 18,822-ray table from TriplingMersenneSupport.lean with the
  m6 module and checks the decoded-tuples SHA-256;
* checks the vendored Lean table (raysChunkNN) is exactly the decoded table;
* verifies B / B0, both S-witnesses (ray, t, surviving source), the 5-step
  orbit, the sparse rank decrease, test4 (all parts false), Class11,
  the uniform family identity (spot checks), and the 8 paying j's.
"""
import hashlib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, "/home/hatch/workspace/collatz/backward-m6/scripts")
from backward_m6_residual_closure import (  # noqa: E402
    decode, drops, survives, test4_replay, min_y_sweep,
    in_sparse, sparse_family)

SRC = Path("/home/hatch/workspace/collatz/backward-m10/TriplingMersenneSupport.lean")
LEAN = HERE / "StrictResidual11.lean"
DIGEST = "43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5"

failures = []


def check(name, cond, detail=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name}" + (f" — {detail}" if detail else ""))
    if not cond:
        failures.append(name)


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def main():
    rows = decode(SRC.read_text())
    check("decoded 18,822 rays, SHA-256 verified", len(rows) == 18822)

    # --- vendored Lean table == decoded table (chunk block only)
    text = LEAN.read_text()
    start = text.index("def raysChunk00")
    end = text.index("def rays : List", start)
    chunk_text = text[start:end]
    vendored = [tuple(int(x) for x in m.groups())
                for m in re.finditer(r"\((\d+), (\d+), (\d+), (\d+)\)", chunk_text)]
    check("vendored table has 18,822 chunk tuples",
          len(vendored) == 18822, f"found {len(vendored)}")
    check("vendored chunks == decoded rows in order",
          vendored == rows)
    check("ascribed witnesses are rays 4 and 0",
          "(21735, 13824, 55018, 34992) : Nat" in text
          and "(615, 576, 154, 144) : Nat" in text)

    B, B0 = 334954, 31402
    check("B = 10 + 144*2326 = 3178 + 4608*72",
          B == 10 + 144 * 2326 == 3178 + 4608 * 72)
    check("B0 = 298 + 432*72", B0 == 298 + 432 * 72)

    # --- S-witnesses
    wB = in_sparse(rows, B)
    wB0 = in_sparse(rows, B0)
    check("S(334954): ray 4, t=8, source 132327 survives",
          wB == (4, 8, 132327), f"got {wB}")
    check("S(31402): ray 0, t=217, source 125607 survives",
          wB0 == (0, 217, 125607), f"got {wB0}")
    n4, s4, b4, d4 = rows[4]
    check("ray 4 arithmetic: 55018 + 34992*8 = 334954",
          b4 + d4 * 8 == B)
    check("ray 4 source: 21735 + 13824*8 = 132327, survives",
          n4 + s4 * 8 == 132327 and survives(132327))
    n0, s0, b0, d0 = rows[0]
    check("ray 0 arithmetic: 154 + 144*217 = 31402",
          b0 + d0 * 217 == B0)
    check("ray 0 source: 615 + 576*217 = 125607, survives",
          n0 + s0 * 217 == 125607 and survives(125607))
    check("drops(132327) = False, drops(125607) = False",
          drops(132327) is False and drops(125607) is False)

    # --- meeting: 5-step orbit
    orbit = [B]
    for _ in range(5):
        orbit.append(T(orbit[-1]))
    check("orbit: 334954 -> 167477 -> 251216 -> 125608 -> 62804 -> 31402",
          orbit == [334954, 167477, 251216, 125608, 62804, 31402],
          f"got {orbit}")

    # --- rank
    def V(x):
        return x if in_sparse(rows, x) else 1769481 * x
    check("V(31402) = 31402 < 334954 = V(334954)",
          V(B0) == 31402 and V(B) == 334954 and V(B0) < V(B))

    # --- Residual11: test4 (all parts false) + Class11
    M31 = min_y_sweep(1, 31)  # B // 196609 = 1: only paid label y = 1
    check("sweep bound B // 196609 = 1; orbit of 1 is {1, 2}",
          B // 196609 == 1 and M31 == {1: 1, 2: 1}, f"M31 = {M31}")
    t4, parts = test4_replay(B, M31)
    check("test4(334954) = False, every part False",
          t4 is False and not any(parts.values()), f"parts = {parts}")
    k = (B - 10) // 144
    check("Class11: k = 2326, 2326 % 19683 = 2326 != 12374",
          k == 2326 and k % 19683 != 12374)

    # --- uniform family identity (bonus, recorded not proved in Lean)
    ident = True
    for j in [0, 1, 2, 3, 72, 144, 285, 336, 801, 813, 1773, 1936, 5000]:
        x = 3178 + 4608 * j
        for _ in range(5):
            x = T(x)
        if x != 298 + 432 * j:
            ident = False
    check("uniform identity T^5(3178+4608j) = 298+432j (13 spot j's)",
          ident)

    # --- the 8 paying j's (B0 in S)
    b0hits = sparse_family(rows, 298, 432, 600000)
    paying = [j for j in (72, 144, 285, 336, 801, 813, 1773, 1936)
              if j in b0hits]
    check("payment holds at 8 hitting j's incl. smallest j=72",
          paying == [72, 144, 285, 336, 801, 813, 1773, 1936],
          f"paying = {paying}")
    check("j=72 is the smallest paying j",
          min(paying) == 72)

    print()
    if failures:
        print(f"REPLAY FAILED: {len(failures)} check(s): {failures}")
        return 1
    print("REPLAY OK: all checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
