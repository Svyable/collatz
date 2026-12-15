# Ranked gate elimination — logic / dynamical systems bridge

Base: cf3401d3b3e0a4a10c5c293122f3829491437d11.
Toolchain: leanprover/lean4:v4.35.0-rc2 (Lean commit 11acb17ec6b07a8f9e9173e6845197929540936b).
Source: Collatz/RankedElimination.lean.

## Exact result

For an arbitrary type, base relation, and natural-ranked directed gate relation,
a rule which proves every gate preserves every base-invariant predicate assuming
all strictly lower-ranked gates preserve that same predicate is equivalent to
every gate preserving every base-invariant predicate unconditionally. The proof
is strong induction on the rank. It uses no decrease of the base orbit itself.

The specialization step_rule_iff takes arbitrary step, target, admitted and
rank functions. For the Collatz engine substitute collatzStep for step and
fun B => 9 * B - 1 for target; admitted must include the actual positivity and
sparse/residual conditions of the intended reduction. No transfer of sparse
membership or validity of an external reduction is asserted.

The first_failure theorem says that a failing gate for a fixed predicate at
rank r implies a failing gate for the same predicate at some rank s <= r,
with every strictly lower-rank gate valid for that predicate. It is a
symbolic minimal-obstruction result, not a computable decision procedure.

## Bridge to existing graph language

PaidConnectivity.iff_rank_comparison converts a rank-paid graph certificate
to precisely the local label-transport obligation (with the admitted domain
and rank pinned). RankedElimination.step_rule_iff eliminates those paid
premises if the local obligation is supplied for every admitted parent.
The graph component predicate in PaidConnectivity.complete explains why
termination-only evidence cannot be substituted without a separate theorem.
The remaining arithmetic task is to construct all those local certificates.
Neither that task, the external StepOn adapter, nor Collatz is proved here.

## Replay

Run from the repository root:

    elan run leanprover/lean4:v4.35.0-rc2 lean -DautoImplicit=false -DrelaxedAutoImplicit=false Collatz/RankedElimination.lean

Expected: four axiom-free declarations; first_failure uses only propext,
Classical.choice, Quot.sound. No Mathlib cache is required for this module.
The full project import and axiom allowlist are updated; full repository CI
is separate from this standalone replay.
