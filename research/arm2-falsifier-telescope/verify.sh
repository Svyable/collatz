#!/usr/bin/env bash
# From-scratch verification of the arm-2 falsifier + telescope packet.
# Requires Lean 4.35.0-rc2 on PATH (see lean-toolchain at repo root).
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true Arm2Falsifier.lean | tee Arm2Falsifier-build.log
! grep -q sorryAx Arm2Falsifier-build.log
lean -DwarningAsError=true Telescope.lean | tee Telescope-build.log
! grep -q sorryAx Telescope-build.log
python3 arm2_ball_search.py
echo "ARM2-FALSIFIER-TELESCOPE VERIFY OK"
