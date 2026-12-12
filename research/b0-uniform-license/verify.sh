#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true Obstruction.lean | tee Obstruction-build.log
! grep -q sorryAx Obstruction-build.log
! grep -nE 'sorry|admit|native_decide' Obstruction.lean
python3 check.py
echo "B0-UNIFORM VERIFY OK"
