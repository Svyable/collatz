"""Generate Lean certificate obligations from the pinned packed request table.

The Python output is untrusted: Lean checks each decoded block and composes
the checked blocks against the entire pinned list. This is a source-slice
replay, not an import or a build of the full upstream proof.
"""
from hashlib import sha256
from itertools import accumulate
from math import gcd
from pathlib import Path
import re
import sys

support = Path(sys.argv[1])
sparse = Path(sys.argv[2])
shortcut = Path(sys.argv[3])
out = Path(sys.argv[4])
out.mkdir(parents=True, exist_ok=True)

def pinned(path, digest):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"incorrect source pin: {path}")
    return raw.decode("utf-8")

packed_text = pinned(support, "7a38fe01c706f71aa052520392757952043e893a6132092bf551352b34e19a38")
sparse_text = pinned(sparse, "4af9557c39fd9b3bb15ab9aa4ead1ccfb40ad4605d7d5ccb7b3130343bd1fd15")
prefix = sparse_text[sparse_text.index("namespace CollatzConjecture"):sparse_text.index("/-- Longer ordinary lookahead")]
shortcut_text = pinned(shortcut, "af36d53afaf122ca4d0e82772706b5a4e3ece6c30f9c28b8ef5606da5ac4875b")
step = shortcut_text[shortcut_text.index("def shortcutStep"):shortcut_text.index("\ntheorem exists_collatzIterate")]
prefix = prefix.replace("open TriplingAffineRoute\n", "")
(out / "PinnedSparse.lean").write_text("import Collatz.Engine\n\nnamespace CollatzConjecture\n" +
    step + "\nend CollatzConjecture\n\n" + prefix +
    "\nend CollatzConjecture.TriplingOneFamilySparseRequests\n")

table = packed_text[packed_text.index("namespace CollatzConjecture"):packed_text.index("\ndef mersenneRay")]
table = table.replace("open TriplingOneFamilySparseRequests TriplingMersenneArithmetic",
                      "open TriplingOneFamilySparseRequests")
(out / "PinnedTable.lean").write_text("import PinnedSparse\n\n" + table +
    "\ndef decodeChunk (r : ℕ × ℕ × String) : List RequestRay := readRows r.1 r.2.1 (unpack r.2.2)\n"
    "end CollatzConjecture.TriplingMersenneSupport\n")

# replay.py uses its first argument as the packed source file. Its data and
# arithmetic here propose leaf witnesses but are not accepted as proof.
import replay  # noqa: E402

A = 144 * 2**50
chunks = re.findall(r'\((\d+),\s*(\d+),\s*"([^"]+)"\)', replay.packed)
starts = list(accumulate([2] + [int(n) for n, _, _ in chunks]))
assert len(chunks) == 295 and starts[-1] == 18822

def leaf(row):
    data = replay.reduced_ray(row, A)
    if data is None:
        return None
    q, _, y, stride = data
    t0 = (10 + A*q - row[2]) // row[3]
    assert t0 < A // gcd(A, row[3])
    x, slope = y, stride
    for h in range(1, y.bit_length()+1):
        assert slope % 2 == 0
        slope = slope * 3 // 2 if x % 2 else slope // 2
        x = replay.T(x)
        if 0 < x < y and slope <= stride:
            assert stride % 2**h == 0
            return t0, h, stride // 2**h
    raise ValueError(f"No affine drop witness: {row}")

def leaves(a, b):
    return [x for row in replay.rays[a:b] if (x := leaf(row)) is not None]

def lean_list(seq):
    return "[" + ", ".join("⟨%d, %d, %d⟩" % x for x in seq) + "]"

header = """open Collatz.SeamLink
open CollatzConjecture.TriplingMersenneSupport
set_option maxRecDepth 50000
set_option maxHeartbeats 0
"""
n_leaves = len(leaves(0, 2))
modules = []
for start in range(0, len(chunks), 16):
    module = f"SeamBatch{start//16:02d}"
    modules.append(module)
    code = "import LinkAssembly\n\n" + header
    for i in range(start, min(start+16, len(chunks))):
        n, prev, bits = chunks[i]
        ls = leaves(starts[i], starts[i+1])
        n_leaves += len(ls)
        code += (f'\ntheorem checked_{i:03d} : checkBlock (decodeChunk ({n}, {prev}, "{bits}")) '
                 f'{lean_list(ls)} = true := by decide\n')
    (out / f"{module}.lean").write_text(code)
assert n_leaves == 317

assembly = "".join(f"import {m}\n" for m in modules) + "\n" + header
ls0 = lean_list(leaves(0, 2))
assembly += f"\ntheorem checkedInitial : checkBlock initialRequests {ls0} = true := by decide\n"
assembly += "\ntheorem verifiedChunks : Verified chunks := by\n  unfold chunks\n"
for i in range(len(chunks)):
    assembly += f"  apply Verified.cons _ checked_{i:03d}\n"
assembly += "  exact Verified.nil\n"
assembly += """
theorem pinned_exclusion (q : ℕ) : ¬ S (10 + 144 * 2^50 * q) :=
  exclusion_of_checks checkedInitial verifiedChunks q

#print axioms pinned_exclusion
"""
(out / "SeamCertificate.lean").write_text(assembly)
