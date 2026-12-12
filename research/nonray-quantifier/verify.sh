#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake env lean -DwarningAsError=true research/nonray-quantifier/NonRayQuantifier.lean | tee /tmp/nonray-quantifier.log
! grep -Eq "sorry|error" /tmp/nonray-quantifier.log
python3 -O research/nonray-quantifier/check.py
echo "nonray-quantifier VERIFY OK"
