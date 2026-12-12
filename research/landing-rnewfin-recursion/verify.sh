#!/usr/bin/env bash
# Landing identification + R_newFin recursion verification.
# Builds the T1 packet first (its verify.sh: machinery, 49 certs,
# assembly, telescope, anchor test), then this packet against its
# oleans. Requires Lean 4.35.0-rc2 on PATH.
set -euo pipefail
cd "$(dirname "$0")"
bash ../t1-stepon-assembly/verify.sh
export LEAN_PATH="../t1-stepon-assembly:."
# T1 verify.sh checks T1Assembly.lean but emits no olean for it.
(cd ../t1-stepon-assembly && LEAN_PATH=. \
  lean -DwarningAsError=true -o T1Assembly.olean T1Assembly.lean) \
  | tee T1Assembly-build.log
! grep -q sorryAx T1Assembly-build.log
lean -DwarningAsError=true -o Recursion.olean Recursion.lean | tee Recursion-build.log
! grep -q sorryAx Recursion-build.log
lean -DwarningAsError=true -o Landing.olean Landing.lean | tee Landing-build.log
! grep -q sorryAx Landing-build.log
lean -DwarningAsError=true Assembly.lean | tee Assembly-build.log
! grep -q sorryAx Assembly-build.log
! grep -rnE 'sorry|admit|native_decide' Recursion.lean Landing.lean Assembly.lean
python3 landing_checks.py
echo "LANDING-RNEWFIN-RECURSION VERIFY OK"
