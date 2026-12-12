# mAIth → Collatz Lean intake

The Frontier witness finder exports version-1 exact bounded candidate JSON. This intake independently recomputes the entire schema from canonical k (30 digits maximum) and cap (0–2000), compares every field, rejects duplicate/unknown keys and oversized files, and emits a fixed Lean template containing only reconstructed integers. It imports the merged conditional theorem from Collatz/PrincipiaDescent.lean. Kernel `decide` checks the closed witness and the second theorem instantiates the conditional comparison. Both transitive axiom reports must pass. No user-supplied Lean, arbitrary file paths from dispatch, secrets or write permissions.

## Submit a candidate

Export JSON from mAIth, then share it with a researcher/maintainer. Do not include private information. A maintainer with repository Actions access can run [mAIth descent candidate intake](https://github.com/Svyable/collatz/actions/workflows/maith-descent-intake.yml) on main, using the JSON's parameter and maxSteps. The workflow reconstructs its own candidate and does not trust the sender. Download the run artifact containing candidate.json, Candidate.lean, lean.log and receipt.json when a witness exists. No-witness runs contain candidate.json and a non-certification receipt only. For complete supplied-file replay, use locally:

```sh
python3 scripts/maith_descent_intake.py prepare --candidate /path/to/export.json --out intake-output
lake build Collatz.PrincipiaDescent
set -o pipefail
lake env lean intake-output/Candidate.lean 2>&1 | tee intake-output/lean.log
python3 scripts/maith_descent_intake.py receipt --out intake-output
```

Only run Lean if prepare reports found=true. The receipt is provenance for a successful trusted workflow run, not a signature: verify the run, commit, toolchain, exact proof/log hashes and axiom output rather than trusting a standalone JSON. PR runs certify the known fixture only for testing; do not ingest a fork PR receipt as trusted research. Manual workflow runs must use main. A timeout or failure produces no passing receipt. Nothing automatically submits PRs or writes back to mAIth.

This proves a finite arithmetic witness and a conditional comparison; it does not establish the paid-interval premise, sparse admission, Residual11 membership, novelty, uniform coverage, or the conjecture. Browser export, trusted kernel receipt, editorial review, and publication are distinct states.
