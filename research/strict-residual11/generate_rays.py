#!/usr/bin/env python3
"""(Re)generate the vendored 18,822-ray table in StrictResidual11.lean.

Decodes TriplingMersenneSupport.lean with the m6 module's `decode`
(which asserts the decoded-tuples SHA-256
43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5)
and replaces the chunk block (the `def raysChunkNN` definitions through
the `def rays` append-chain) in StrictResidual11.lean.

The table is split into 500-ray chunks: a single 18,822-element list
literal exceeds Lean's elaborator recursion depth / heartbeat budget,
while 500-element chunks elaborate comfortably under the defaults.
`rays` is the append-chain of the chunks, so `rays[0]?` / `rays[4]?`
lookups still reduce by unfolding only the first chunk.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
M6 = Path("/home/hatch/workspace/collatz/backward-m6/scripts")
SRC = Path("/home/hatch/workspace/collatz/backward-m10/TriplingMersenneSupport.lean")
OUT = HERE / "StrictResidual11.lean"
CHUNK = 500

sys.path.insert(0, str(M6))
from backward_m6_residual_closure import decode  # noqa: E402

rows = decode(SRC.read_text())
assert len(rows) == 18822, len(rows)
assert rows[0] == (615, 576, 154, 144), rows[0]
assert rows[4] == (21735, 13824, 55018, 34992), rows[4]

chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)]
out = []
for ci, ch in enumerate(chunks):
    out.append(f"def raysChunk{ci:02d} : List (Nat × Nat × Nat × Nat) := [")
    for j, (n, s, b, d) in enumerate(ch):
        comma = "," if j < len(ch) - 1 else ""
        out.append(f"  ({n}, {s}, {b}, {d}){comma}")
    out.append("  ]")
    out.append("")
names = " ++ ".join(f"raysChunk{ci:02d}" for ci in range(len(chunks)))
out.append("def rays : List (Nat × Nat × Nat × Nat) :=")
out.append(f"  {names}")
block = "\n".join(out)

lines = OUT.read_text().split("\n")
start = next(i for i, l in enumerate(lines) if l.startswith("def raysChunk00"))
end = next(i for i in range(start, len(lines))
           if lines[i].startswith("def rays : List"))
# `def rays` spans two lines (header + append chain); end at the append line
end = end + 1
new = lines[:start] + block.split("\n") + lines[end + 1:]
OUT.write_text("\n".join(new))
print(f"wrote {len(rows)} rays in {len(chunks)} chunks into {OUT}")
