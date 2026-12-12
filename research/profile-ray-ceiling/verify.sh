#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true Ceiling.lean | tee Ceiling-build.log
! grep -q sorryAx Ceiling-build.log
! grep -nE 'sorry|admit|native_decide' Ceiling.lean
python3 -O check.py
echo "PROFILE-RAY-CEILING VERIFY OK"
