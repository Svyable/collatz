#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true Rays.lean | tee Rays-build.log
! grep -q sorryAx Rays-build.log
! grep -nE 'sorry|admit|native_decide' Rays.lean
python3 check.py
cc -O2 -o census census.c
./census
echo "PROFILE-RAY VERIFY OK"
