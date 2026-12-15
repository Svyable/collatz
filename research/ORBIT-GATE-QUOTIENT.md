# Orbit-component quotient of the rank-paid graph

Status: generic core compiled and axiom-audited locally on Lean 4.35.0
(stable). Repository-pinned Lean 4.35.0-rc2 / Mathlib integration awaits
CI. This is a structural reduction, not a Collatz proof or residual shrink.

## Bridge

Combine the exact paid-connectivity characterization (PaidConnectivity)
with the canonical orbit minimum (BasinFloor, main cf3401d).
For a deterministic map f, let N(x) be the minimum of the asynchronous
orbit component of x. Each original paid comparison (a,b) projects to
(N(a), N(b)); ordinary orbit edges disappear. The original paid comparison
is valid for every respecting invariant predicate iff the two target
minima are connected by a finite undirected path of projected paid edges.

The quotient is exact in both directions, not a bounded-depth approximation.
It is noncomputable in general; this does not supply an algorithm for N.

## Necessary first-gate condition

If the two target endpoints do not coalesce, every valid rank-paid path
must cross out of the source orbit component along at least one actual
paid gate. For a sparse wallet B, the gate must be admitted and satisfy
rank(c) < rank(B). Its two endpoints c and 9c-1 must lie on opposite
sides of the source component. The symmetric condition applies to the
target component by reversing the path.

This gives a backwards specification for a proof search: seek a paid
gate whose endpoint coalesces with the source and whose other endpoint
leaves the component. A bounded search failure does not establish that
no such gate exists. Intermediate gate rank is always measured against
the original B. No sparse transfer, uniform clock, or Collatz assumption
is used.

## Reproduction

`elan run leanprover/lean4:v4.35.0 lean Collatz/OrbitGateQuotient.lean`
was run locally: path_sound, path_complete, iff_projected_path axiom-free;
first_crossing and original_crossing use only propext, Classical.choice,
Quot.sound. The adapter is included in the root build and standard axiom
audit. Pinned integration is not certified until that build passes.
