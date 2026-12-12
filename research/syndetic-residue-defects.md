# Syndetic orbit-invariance defects (free variant)

Status: strict local kernel replay passed on Lean v4.35.0-rc2, exit 0; all 16 named declarations report only standard axioms (no admitted holes). Exact-head CI still required. Written proof and independent bounded computational replay included. This is a free variant of the invariant-label obstruction, not a resolution of the formal-conjectures Collatz theorem and not a mathematical priority claim.

## Scan and source pins

- Open source target: https://github.com/Svyable/formal-conjectures/blob/main/FormalConjectures/Wikipedia/CollatzConjecture.lean (file blob f357510330b4cfccb54f545969e074cb9a241652); standard unaccelerated map. The shortcut used here takes the odd step followed by one halving. Its invariant predicates are exactly the standard-map invariant predicates, because the halving of 3n+1 is legal.
- Existing pyramid: merged PR #72, 513c889000f6dcdc5f07100a718a441213e8d3a7, ResidueObstruction.lean (blob 1d5226cfdcc590d26df1b7ac93de6d0c5d722b23), no nonconstant globally periodic invariant predicate.
- Literature: The Collatz conjecture and De Bruijn graphs, https://www.sciencedirect.com/science/article/pii/S001935771300027X, defines modular edges by existence of positive integer representatives. A related public claim about automatic and eventual predicates is at https://rstation.ai/r/collatz/posts/53?after=jF-8gmDj7B7zKxXt ; this is not a verified novelty search and no priority is asserted.
- Palomar: checked https://palomar-registry.org/ and public indexed Collatz entries, including https://palomar-registry.org/entry?id=PALOMAR-2026-10-15-000013&version=1 (positive density, different claim). No exact duplicate located in that limited check; registry rows are not evidence of novelty. No submission made.
- Scan also rejected FC Erdős 650 and 1005 as already solved, and Erdős 123 snug as duplicate risk (https://github.com/google-deepmind/formal-conjectures/issues/6591 reports a public proof).

## Spec and backwards chain

Let T be the shortcut, P any label, N a cutoff, m>0 a period of P on [N,infinity). If x,y>=N disagree, every interval [L,L+2m) with L>=2N contains n with P(n) not equivalent to P(T(n)). The bound is sharp: P(n) iff 3 divides n, m=3; exactly n=3 modulo 6 are defects, leaving five consecutive nondefects infinitely often.

1. Tail-period shifts by arbitrary multiples.
2. Exact arithmetic T(n+2K)=T(n)+K or T(n)+3K depending on parity.
3. If also eventually invariant, translate P by K=(N+1)m to a globally periodic invariant Q. Apply the existing period-collapse theorem. Transfer constancy back to the original tail.
4. Defects themselves repeat with period 2m for n>=2N (T(n)>=n/2).
5. If a late length-2m block had no defect, repeat the defect-free block by strong induction to obtain eventual invariance. Lift the disagreeing pair to this cutoff, contradiction.
6. For exact positive orbit invariance, doubling moves each label arbitrarily far out, so eventual constancy implies constancy at every positive integer. Thus an orbit trap cannot be eventually periodic and have a positive member.

Pyramid → bridge → clone → reflect: the period-collapse theorem is an imported certified dependency; the tail extension, defect-period identity and sharp block theorem are new proof obligations on this branch. The finite-gate trap adapter inherits no status until compiled. No transfer from density or finite masks to unrestricted pointwise Collatz.

## Tests

Independent exact integer enumeration: all 8,166 nonconstant binary residue masks for m=2..12, with 2m residues per mask, had at least one defect; the maximum cyclic defect gap divided by m was 2, attained at m=3, mask {0}. Maximum gaps for m=2..12: 3,6,7,8,12,12,13,18,19,18,24. This is computational evidence, not the universal theorem. Positive: constant label. Falsifier: multiples of 3 have gaps of 5 defect-free integers. Boundary: zero is its own component. Perturbation pair: True and n != 1 agree from 2 onward, but the latter is not invariant at 1. Heuristic null: any finite all-true prefix can be extended to a disagreeing label without structural assumptions.

## Replay and acceptance

Independent replay: `python3 scripts/syndetic_defects_replay.py` (finite sanity, not a proof).

Local replay repaired a pre-existing unused simp argument in `ResidueObstruction.lean`, two deprecated simp names, and the decidability test; no statement changed. The final proof blob is `bd8cba5e9e8eafb62edfc76ff551684b58d9af3d`, the repaired dependency blob `0f8864830f30a985bb85a49461af94b77f3b57db`. Both were compiled in the isolated replay with warnings as errors.

From repo root, with pinned Lean:
    export LEAN_PATH=.
    lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Collatz/FiniteGate.olean Collatz/FiniteGate.lean
    lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Collatz/ResidueObstruction.olean Collatz/ResidueObstruction.lean
    lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Collatz/SyndeticDefect.lean

Exact-head CI: exit zero, no placeholders, 16 named axiom audits with standard axioms only. Merge only on green CI and a mergeable exact head.

## Next flip

A genuine counterexample component would have a non-eventually-periodic membership predicate. This theorem also quantitatively rejects even approximate periodic tail templates with finitely many transition defects. Next: target non-periodic finite-state labels, or prove a structural restriction on actual arithmetic traps. No Collatz solution and no claim that every possible trap has a finite-state description.
