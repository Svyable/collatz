#!/usr/bin/env bash
# From-scratch verification of the paid14 + Lemma D steps + arm2 residues packet.
# Requires Lean 4.35.0-rc2 on PATH (see lean-toolchain at repo root).
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true -o PaidGlue.olean PaidGlue.lean
LEAN_PATH=. lean -DwarningAsError=true -o PaidMach.olean PaidMach.lean
LEAN_PATH=. lean -DwarningAsError=true -o Test4Check.olean Test4Check.lean
for j in 155664 208881 217072 218358 220528 233488 261136 261366 \
         288784 310518 344080 383473 399376 421105; do
  LEAN_PATH=. lean -DwarningAsError=true "J$j.lean" | tee "J$j-build.log"
  ! grep -q sorryAx "J$j-build.log"
done
lean -DwarningAsError=true -o LemmaDCore.olean LemmaDCore.lean
LEAN_PATH=. lean -DwarningAsError=true LemmaDSteps.lean | tee LemmaDSteps-build.log
! grep -q sorryAx LemmaDSteps-build.log
LEAN_PATH=. lean -DwarningAsError=true Arm2Residues.lean | tee Arm2Residues-build.log
! grep -q sorryAx Arm2Residues-build.log
python3 arm2_bfs_residues.py
echo "PAID14-LEMMA-D-ARM2 VERIFY OK"
