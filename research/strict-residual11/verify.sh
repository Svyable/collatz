#!/usr/bin/env bash
# Verify the strict-Residual11 packet: standalone Lean check with warnings as
# errors, a transitive axiom audit (standard axioms only), a sorry/admit
# scan, and the Python replay. No Mathlib build is needed (core-only Lean).
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin=${LEAN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
"$lean_bin" --version
"$lean_bin" --version | grep -Fq '4.35.0-rc2'
if grep -nE 'sorry|admit' StrictResidual11.lean; then
  echo "FAIL: sorry/admit found in StrictResidual11.lean" >&2
  exit 1
fi
"$lean_bin" -DwarningAsError=true StrictResidual11.lean | tee "$temp/StrictResidual11.lean.log"
python3 - "$temp" <<'PY'
import re, sys
from pathlib import Path
d = Path(sys.argv[1])
log = (d / "StrictResidual11.lean.log").read_text()
hits = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
hits += [(name, "") for name in re.findall(
    r"^'([^']+)' does not depend on any axioms$", log, re.M)]
assert len(hits) == len({name for name, _ in hits}) == 13, (
    "expected 13 audited declarations, got", len(hits))
for name, axioms in hits:
    ax = set(axioms.split(", ")) if axioms else set()
    assert ax <= {"propext", "Quot.sound", "Classical.choice"}, (name, axioms)
print("13 named declarations passed transitive axiom audit")
PY
python3 replay.py
