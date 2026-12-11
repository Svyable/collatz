#!/usr/bin/env bash
# From-scratch verification of the Lemma D final assembly packet.
# Requires Lean 4.35.0-rc2 on PATH (see lean-toolchain at repo root).
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true -o LemmaDCore.olean LemmaDCore.lean
LEAN_PATH=. lean -DwarningAsError=true -o LemmaDSteps.olean LemmaDSteps.lean | tee LemmaDSteps-build.log
! grep -q sorryAx LemmaDSteps-build.log
LEAN_PATH=. lean -DwarningAsError=true LemmaDFinal.lean | tee LemmaDFinal-build.log
! grep -q sorryAx LemmaDFinal-build.log
LEAN_PATH=. lean -DwarningAsError=true OrbitJoin.lean | tee OrbitJoin-build.log
! grep -q sorryAx OrbitJoin-build.log
echo "LEMMA-D-FINAL VERIFY OK"
