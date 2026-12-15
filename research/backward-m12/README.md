# Backward Method 12 — Six Elementary Lean Formalizations (Collatz)

Standalone core-Lean file (no imports, no Mathlib): `BackwardM12Elementary.lean`.

## Verdicts (all six priorities CERTIFIED)

| # | Item | Theorem(s) | Axioms |
|---|------|-----------|--------|
| 1 | Integral inverse ⟹ positive realizability | `integral_inverse_realizes` | propext, Classical.choice, Quot.sound |
| 2 | Strengthened dominance (Δ > 0 ⟹ 0 < m < n) | `strengthened_dominance` | propext, Classical.choice, Quot.sound |
| 3 | Cross-length residue lifting (AP lifting) | `realizes_add_pow`, `ap_integrality`, `ap_integrality_cases`, `ap_difference`, `ap_contractive`, `ap_balanced`, `ap_expansive` | propext, Classical.choice, Quot.sound |
| 4 | Contractive progression certificate v = 110 | `contractive_110_progression`, `contractive_110`, `contractive_110_coalescence` | propext, Quot.sound |
| 5 | Monotonicity of dominance under word extension | `dominance_extends` | propext, Quot.sound |
| 6 | Coalescence invariant + Collatz equivalence | `envL_*`, `coalH_*`, `envInf_*`, `coalHInf_*`, `collatz_equiv` | propext, Classical.choice, Quot.sound |

52 theorems total, 0 sorry, standard axioms only. `iterN_stepN` depends on no axioms at all.

## Check (replayable)

```sh
~/.elan/bin/lean -DwarningAsError=true research/backward-m12/BackwardM12Elementary.lean
```

Lean 4.35.0-rc2 (repo `lean-toolchain` pin), exit 0. The `#print axioms` lines at
the end of each section are the audit.

**Build pending:** the in-repo `lake build` was not run — no Mathlib oleans exist on
this VM, so a full lake build is not feasible locally. The standalone check above is
the certification. Before merge, run `lake build` (or the repo's verify) on a machine
with the Mathlib cache.

## Grounding

Grounded in PR #36 (`research/coalescence-packets-20261210`, head 16d9642): nothing
already Lean-checked there is re-derived. The unequal-clock progression, odd-budget
inequalities, pure-climb shadow bounds, and atlas-depth progression are PR #36's;
the E_L envelope, H(n) invariant + Collatz equivalence, strengthened dominance,
v=110 certificate, dominance monotonicity, and AP lifting theorem are this PR's.
The v=110 certificate is the coalescence chart (4, 9, 3, 8, 0, 3) in bare arithmetic
form — the chart *definition* is the definition coordinator's, as are the
definitions of inverse efficiency, arithmetic admissibility, contractive
certificate, residue shielding, and dominance covering. The `Dominates` pair form
used for priorities 2/5 is this file's reconstruction of the forwarded notion;
the single-word Δ(w) with canonical B-maximal word is future work pending the
coordinator's dominance-covering definition.

## Future work (not this PR)

7. Residue shielding structure. 8. Completeness of contractive certificates.
9. Universal dominance covering (open research). The breakthrough for those: a
structural theorem that arithmetic admissibility cannot permanently exclude every
sufficiently contractive inverse word along a forward orbit. The exact finite
inverse padding cutoff (Euler-period compression, written-only in PR #36) is also
future work.

## Constraints respected

Coalescence debt theorem, fixed-depth obstruction, and pure-climb barrier are
stated as constraints on the program, not violated by any theorem here. No
Palomar submission, no upstream formal-conjectures change, no external message.
Do not merge — landing coordinator owns the merge tap.
