#!/usr/bin/env bash
# Explicit opt-in: large external build, pinned to the inspected commit.
set -euo pipefail
sha=11eed2df36508618af4ec2a3df933af752e8d6d2
dir="${1:-$(mktemp -d)}"
git clone --no-checkout https://github.com/PrincipiaMathOrg/collatz-low-clocks.git "$dir"
cd "$dir"
git checkout --detach "$sha"
test "$(git rev-parse HEAD)" = "$sha"
lake exe cache get
lake build +Collatz.Community.Ledger.OneFamilyReduction +Collatz.Community.Ledger.OneFamilyStepBridge
cat > AuditProfile214.lean <<'EOF'
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.OneFamilyStepBridge
#print axioms CollatzConjecture.OneFamilyReduction.collatz_iff_profile214
#print axioms CollatzConjecture.OneFamilyStepBridge.collatz_iff_stepOn_residual11
EOF
lake env lean AuditProfile214.lean | tee audit-profile214.log
python3 - <<'PY'
import re
from pathlib import Path
s = Path('audit-profile214.log').read_text()
for name in ['CollatzConjecture.OneFamilyReduction.collatz_iff_profile214',
             'CollatzConjecture.OneFamilyStepBridge.collatz_iff_stepOn_residual11']:
    m = re.search(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", s)
    if not m:
        raise SystemExit("Missing axiom report: " + name)
    axioms = {a.strip() for a in m.group(1).split(',') if a.strip()}
    assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
    print(name, sorted(axioms))
PY
