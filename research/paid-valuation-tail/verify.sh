#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lean -DwarningAsError=true PaidTail.lean | tee "$audit"
diff -u axioms.txt "$audit"
node replay.mjs
