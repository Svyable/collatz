#!/usr/bin/env bash
# Front3 verification: MirrorId Lean bridge lemmas (core-only) +
# computational clock/license replay. Requires Lean 4.35.0-rc2, cc, python3.
set -euo pipefail
cd "$(dirname "$0")"
lean -DwarningAsError=true MirrorId.lean | tee MirrorId-build.log
! grep -q sorryAx MirrorId-build.log
! grep -nE 'sorry|admit|native_decide' MirrorId.lean
python3 front3.py
echo "FRONT3 VERIFY OK"
