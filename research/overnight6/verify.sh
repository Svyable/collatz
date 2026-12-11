#!/usr/bin/env bash
# From-scratch verification of the overnight6 packet.
# Requires Lean 4.35.0-rc2 on PATH (see lean-toolchain at repo root).
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true -o PaidGlue.olean PaidGlue.lean
LEAN_PATH=. lean -DwarningAsError=true -o PaidMach.olean PaidMach.lean
for f in G17587 G24391 Arm2; do
  LEAN_PATH=. lean -DwarningAsError=true "$f.lean" | tee "$f-build.log"
  ! grep -q sorryAx "$f-build.log"
done
lean -DwarningAsError=true LemmaDCore.lean | tee LemmaDCore-build.log
! grep -q sorryAx LemmaDCore-build.log
python3 arm2_verify.py
echo "OVERNIGHT6 VERIFY OK"
