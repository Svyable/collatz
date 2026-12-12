#!/usr/bin/env bash
# Run from an independently checked-out upstream source tree at the exact revision.
set -euo pipefail
expected=11eed2df36508618af4ec2a3df933af752e8d6d2
[[ "$(git rev-parse HEAD)" == "$expected" ]]
[[ -z "$(git status --porcelain --untracked-files=no)" ]]
lake exe cache get
# The seeded build cache is built from a nearby commit (ce35c04), and neither
# audited module changed between it and the pinned commit — so their oleans
# would come straight from the cache. Lake traces content hashes, so `touch`
# would NOT force a rebuild: delete the two modules' build artifacts so the
# exact reductions pinned here are elaborated fresh and the axiom audit reads
# fresh oleans. Dependencies stay cached (same trust basis as the pinned
# source checkout itself); any that differ from the cache rebuild from source.
if [[ -d .lake/build ]]; then
  for module in OneFamilyReduction OneFamilyStepBridge; do
    find .lake/build -name "$module.*" -delete
  done
fi
for module in OneFamilyReduction OneFamilyStepBridge; do
  lake build "+Collatz.Community.Ledger.$module"
done
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat > "$tmp" <<'LEAN'
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.OneFamilyStepBridge
#check CollatzConjecture.OneFamilyReduction.collatz_iff_profile214
#print axioms CollatzConjecture.OneFamilyReduction.collatz_iff_profile214
#check CollatzConjecture.OneFamilyStepBridge.collatz_iff_stepOn_residual11
#print axioms CollatzConjecture.OneFamilyStepBridge.collatz_iff_stepOn_residual11
LEAN
lake env lean "$tmp" | tee /tmp/profile214-axioms.log
python3 - <<'PY'
import re
from pathlib import Path
log = Path('/tmp/profile214-axioms.log').read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ('CollatzConjecture.OneFamilyReduction.collatz_iff_profile214',
             'CollatzConjecture.OneFamilyStepBridge.collatz_iff_stepOn_residual11'):
    m = re.search(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", log)
    if m is None:
        raise SystemExit('Missing axiom report: ' + name)
    observed = {a.strip() for a in m.group(1).split(',') if a.strip()}
    if not observed <= allowed:
        raise SystemExit('Nonstandard axioms: ' + str(observed - allowed))
    print(name, sorted(observed))
PY
