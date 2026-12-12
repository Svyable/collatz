#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe cache get
lake env lean research/substitution-itinerary/SubstitutionCore.lean | tee /tmp/substitution-lean.log
grep -E "depends on axioms|does not depend on any axioms" /tmp/substitution-lean.log
if grep -rn "sorry" research/substitution-itinerary/SubstitutionCore.lean; then
  echo "SORRY found"; exit 1
fi
python3 research/substitution-itinerary/replay.py
echo "SUBSTITUTION-ITINERARY OK"
