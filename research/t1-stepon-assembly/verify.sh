#!/usr/bin/env bash
# T1 assembly verification: machinery, 49 certificates (one process
# each), assembly, telescope, anchor finite test.
# Requires Lean 4.35.0-rc2 on PATH (lean-toolchain at repo root).
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true -o PaidGlue.olean PaidGlue.lean
LEAN_PATH=. lean -DwarningAsError=true -o PaidMach.olean PaidMach.lean
LEAN_PATH=. lean -DwarningAsError=true -o Test4Check.olean Test4Check.lean
for f in CertJ*.lean CertG*.lean; do
  m="${f%.lean}"
  LEAN_PATH=. lean -DwarningAsError=true -o "$m.olean" "$f" | tee "$m-build.log"
  ! grep -q sorryAx "$m-build.log"
done
LEAN_PATH=. lean -DwarningAsError=true T1Assembly.lean | tee T1Assembly-build.log
! grep -q sorryAx T1Assembly-build.log
lean -DwarningAsError=true OrbitJoinTelescope.lean | tee OrbitJoinTelescope-build.log
! grep -q sorryAx OrbitJoinTelescope-build.log
! grep -rnE 'sorry|admit|native_decide' CertJ*.lean CertG*.lean \
    T1Assembly.lean OrbitJoinTelescope.lean
python3 anchor_minimax.py
python3 anchor222/anchor222.py
echo "T1-STEPON-ASSEMBLY VERIFY OK"
