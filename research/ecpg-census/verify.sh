#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true ChargeFloor.lean | tee ChargeFloor-build.log
! grep -q sorryAx ChargeFloor-build.log
if grep -nE '\b(sorry|admit|native_decide)\b' ChargeFloor.lean; then exit 1; fi
python3 -O check.py
echo "ECPG-CENSUS VERIFY OK"
