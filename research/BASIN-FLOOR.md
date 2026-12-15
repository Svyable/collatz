# Basin-floor: an arithmetic invariant for orbit components

Status: proposed Lean reductions, pending dedicated kernel/axiom CI. No Collatz solution, no novelty claim for standard equivalence relations or minimal-counterexample arguments. Inspired by the definition-first method in Alpöge's December 7, 2026 announcement (statements, not proofs): https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/.

## Definitions and exact bridges

For any self-map f of the naturals, define Meet(x,y) iff f^i(x)=f^j(y) for some independent natural clocks i,j. Composition advances the shared orbit by the other clock. Define floor_f(x) as the least y meeting x. This is noncomputable; a finite orbit search supplies upper bounds, not necessarily its value.

- floor_f(x)=floor_f(y) iff Meet(x,y) iff every f-invariant predicate has the same label at x and y.
- floor is invariant, idempotent, and <= its input. For the Collatz shortcut map it is positive on positive inputs and equals 1 exactly when the input reaches 1.
- A nonunit fixed point of floor can only be 3 or 7 mod 12: even inputs halve, 1 mod 4 inputs descend in two steps, and 2 mod 3 inputs have the smaller odd inverse (2n-1)/3.
- The exact new open frontier PrimitiveFrontier requires every n>1 in those two classes to meet a smaller natural, at arbitrary independent clocks. The candidate theorem is collatzConjecture iff PrimitiveFrontier; neither side is asserted.
- ProfileFloor(k) is equality of floors of 10+144k and 89+1296k, equivalent to all invariant-label comparisons. Merged #11's gate-free theorem implies ProfileFloor on its 12 families without importing a sparse-rank hypothesis.

## Why this is a separate attack

PR #18 already attacks paid comparison graphs; #14/#15/#20 attack rank-paid recursive closure. The basin floor is defined before adding any artificial paid edges. It is a canonical numerical invariant for the ordinary component. No claim that distinct ordinary components cannot become connected under paid edges. The proposed bridge to a paid graph is to quotient its vertices by ordinary basin floor first, retaining only actual paid comparisons as edges. Do not infer that equal finite-horizon minima imply equal basin floors. Exact witness paths certify equality; finite failure to find them does not certify separation.

## Next gaps (in priority order)

1. Certify the current file and the exact reduction against the canonical engine; no new assumptions.
2. For a primitive n, prove that its forward orbit and inverse branches must meet a smaller representative. Search parametric inverse bridges in the two classes, using unequal-clock affine identities as proof certificates. For an affine input family, a verified meeting plus strict inequality covers the entire family, even if neither input descends directly in the meeting clock.
3. On the independently audited upstream Profile214 equivalence, prove the adapter between shortcut definitions and the upstream ReachesOne, then scalarize its exact target. For Residual11, use the original paid rank, not floor rank. The audited upstream StepOn theorem is still a separate gate.
4. A reduction is shipped only after its exact theorem and transitive axiom report pass. A residue census is not a universal cover.

The two residue classes are elementary necessary conditions, not evidence of a new globally strict improvement over every existing reduction. Their purpose is to expose a shared invariant and separate a canonical component from the choice of proof-search strategy.

## Symbolic escape-ray extension

Exact coefficient arithmetic found seven uniform rays that eliminate 42 of the 64 initial primitive residue classes modulo 384. Five use ordinary forward descent. Two use unequal-clock coalescence to a strictly smaller starting representative even though the chosen forward trace stays above the original start:

- n=15+64t, m=13+54t: T^6(n)=T(m)=20+81t.
- n=95+128t, m=71+96t: T^7(n)=T^5(m)=182+243t. This includes n=223+384t, m=167+288t after t→1+3t.

The finite residue mask retains precisely 27, 31, 39, 63, 91, 103, 111, 123, 127, 159, 175, 199, 219, 231, 255, 283, 295, 303, 319, 327, 367, 379 mod 384. The exact candidate theorem collatz_iff_masked_frontier reduces the full conjecture to finding any strictly smaller ordinary component representative on this mask, not to a uniform bounded search. All seven affine ray proofs and the final mask reduction have dedicated axiom checks. Arithmetic traces were checked by exact integer coefficient operations; Lean certification awaits CI. This is a strict refinement of this branch's initial primitive mask only, not a claim of superiority to upstream Profile214 or any known Collatz reduction.
