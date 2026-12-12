#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin=${LEAN:-lean}
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
"$lean_bin" --version
"$lean_bin" --version | grep -Fq '4.35.0-rc2'
for f in profile214/CollatzBridges.lean cross-length/CrossLength.lean pure-climb/ClimbShadow.lean atlas-depth/AtlasDepth.lean; do
  "$lean_bin" -DwarningAsError=true "$f" | tee "$temp/$(basename "$f").log"
done
python3 - "$temp" <<'PY'
import re, sys
from pathlib import Path
d = Path(sys.argv[1])
for file, expected in {
    "CollatzBridges": 124, "CrossLength": 3, "ClimbShadow": 4, "AtlasDepth": 2,
}.items():
    log = (d / f"{file}.lean.log").read_text()
    hits = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
    assert len(hits) == len({name for name, _ in hits}) == expected, (file, len(hits))
    for name, axioms in hits:
        assert set(axioms.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}, (name, axioms)
print("133 named declarations passed transitive axiom audit")
PY
node profile214/profile214-bridge-census.mjs
python3 cross-length/replay.py
python3 pure-climb/replay.py
python3 atlas-depth/replay.py
