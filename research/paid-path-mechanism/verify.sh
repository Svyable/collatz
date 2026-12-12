#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true Mechanism.lean | tee Mechanism-build.log
! grep -q sorryAx Mechanism-build.log
! grep -nE '\b(sorry|admit|native_decide)\b' Mechanism.lean
python3 - <<'PY'
import re
from pathlib import Path
log = Path('Mechanism-build.log').read_text()
names = [
    "reach_iff_all_labels", "not_reach_iff_separates",
    "reach_iff_no_separates", "exists_paid_crossing_of_separated",
    "reach_of_orbit_meet", "paidAt_strict_not_paid",
    "paidAt_succ_of_eq", "exists_min_threshold",
    "stepOn_pointwise_iff_reachAt", "stepOn_iff_reachAt_all",
    "stepOn_iff_no_cutAt", "not_stepOn_iff_exists_cutAt",
    "stepOn_peel_iff", "stepOn_gap_exact", "local_q_iff_reachAt",
    "global_q_iff_reachAt_rank", "local_rule_iff_global",
    "le_threshold_not_eliminable", "adjacent_meeting_reach",
]
for short in names:
    name = 'PaidPathMechanism.' + short
    m = re.search(re.escape("'" + name + "'") +
                  r" depends on axioms: \[([^\]]*)\]", log)
    if m:
        axioms = {a.strip() for a in m.group(1).split(',') if a.strip()}
    elif re.search(re.escape("'" + name + "'") +
                   r" does not depend on any axioms", log):
        axioms = set()
    else:
        raise SystemExit('Missing axiom report: ' + name)
    if not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f'Non-standard axioms for {name}: {axioms}')
    print(name, sorted(axioms))
PY
python3 -O check.py
echo "PAID-PATH-MECHANISM VERIFY OK"
