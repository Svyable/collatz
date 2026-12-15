#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake env lean -DwarningAsError=true research/affine-license-rigidity/Rigidity.lean | tee /tmp/affine-license-rigidity.log
! grep -Eq "sorryAx|error" /tmp/affine-license-rigidity.log
grep -q "propext, Quot.sound" /tmp/affine-license-rigidity.log
python3 research/affine-license-rigidity/check.py
python3 -O research/affine-license-rigidity/check.py
echo "affine-license-rigidity VERIFY OK"
