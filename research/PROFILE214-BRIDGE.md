# Profile 214 × PP-0008 — cross-formulation bridge

Status: **proof candidates, pending independent kernel replay**. No universal Collatz claim.

## Source pin and exact obligation

Principia sync [PR 8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8), head
[11eed2df36508618af4ec2a3df933af752e8d6d2](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2).
Source files under Collatz/Community/Ledger:
- OneFamilyReduction.lean: collatz_iff_profile214, bounded_cover, invariant_below_of_profile214. The 12188-leaf packed certificate is source-visible.
- OneFamilyNormalForm.lean: adjacent, with smaller k0 = 2+3j and larger k = 22+32j.
- OneFamilyStepBridge.lean: collatz_iff_stepOn_residual11, Class11, gateA, gateB.
- OneFamilyResidual.lean: StepOn R quantifies over every shortcut-invariant predicate, positive B, S B, R B, and the rank-below hypothesis.
- OneFamilyPaperSourceRule.lean: collatz_iff_stepOnS, sourceRule_paperRequests.
- TriplingFullHorizonResidual.lean: Residual4 B := test4 (B/144) = false.

Residual11 B := Residual4 B ∧ ¬ Class11 B.
Class11 B := ∃ t, B = 10+144(12374+19683t) ∧ S(gateA t) ∧ S(gateB t),
where gateA t = 10+144(10300+16384t) and gateB t = 10+144(7725+12288t).
S is TriplingMersenneSupport.S, defined by the sparse request predicate on paperRequests.
The upstream PR says the main theorem's import closure is built, not every landed file. Its Lean 4.36.0 differs from our pinned 4.35.0-rc2. Do not import an unverified upstream claim as an axiom.

## mAIth transfer matrix

Reference: [mAIth mastery architecture](https://github.com/Svyable/maith/blob/main/docs/mastery-architecture.md)
(concept nodes, prerequisites, related concepts, formulas, thinkers, explicit evidence).
Apply that architecture to proof obligations rather than multiplying unrelated ideas.
The following are conceptual inspirations, not claims that these thinkers solved Collatz.

| Thinker / concept | Exact translation into this problem | Deliverable or rejection test |
|---|---|---|
| Collatz / functional graphs | Two forward orbits with a shared vertex have the same invariant label | meetLabel |
| Euclid / arithmetic progressions | Split by parity only when the affine coefficient is odd; check every step over a full progression | symbolic certificates |
| Noether / invariants | Replace termination by an arbitrary shortcut-invariant predicate | Invariant, Profile, Adjacent |
| Dijkstra / graph search | Forward and backward orbit edges cost zero logical assumptions; a gate edge consumes a comparison with a smaller rank | explicit paid rank premise |
| Turing / termination | M2/R2 can increase the origin; a loop must have a well-founded measure, not merely pass tests | open uniform F termination |
| Shannon / coding | Compress a residue cover into disjoint minimal dyadic leaves; uncovered branches are explicit | finite census, no inference to infinity |
| Lyapunov / stability | Candidate rank must decrease on every recursive dependency; size alone does not imply sparse rank | reject rank violations |
| Tao / logarithmic density | Density can guide search but cannot discharge universal quantifiers | no density-to-universal inference |

## Result and proof boundary

Independent affine search found 30 prefix-free dyadic cells covering 351/1024 values of j modulo 1024 for Adjacent P j.
It also found 17 cells covering 30/16384 values of k modulo 16384 for Profile P k directly.
These are infinite arithmetic families; the search depth is finite but each equality has a symbolic natural parameter.
Lean source: Collatz/Profile214Bridge.lean. Each row explicitly proves all shortcut steps using parity and linear arithmetic.
The direct certificate uses no induction hypothesis, and the adjacent transport uses only the comparison at k0=2+3j.

The sparse rank is B on S, and 1769481*B outside S. Therefore for a sparse larger parent, the adjacent transport is valid only if the smaller parent is also sparse or satisfies the actual strict rank inequality. A numerical size comparison is insufficient. In fact on this adjacent family, the nonsparse window is impossible: B = 3178 + 4608j, c = 298 + 432j, and 1769481c > B for every j. Thus with B sparse, rank(c) < rank(B) iff c is sparse. The new Lean candidates adjacent_rank_paid_iff and profile_of_sparse_gate_and_cover record exactly this. The theorem profile_of_rank_and_cover keeps this hypothesis explicit.
Neither direct cell density nor adjacent cell density establishes a reduction of Residual11: the cells may already be paid by upstream test4, or the smaller parent may not be paid.
Next: prove a source-pinned intersection with S ∩ Residual11 and apply the adapter only when paid. Investigate whether the intersection is empty; if so use the negative result to guide graph search with M2/R2 and parity-deficit transfers.
The original PP-0008 F termination remains open; see [unsolved-math-lab PR 39](https://github.com/Svyable/unsolved-math-lab/pull/39) and [collatz PR 3](https://github.com/Svyable/collatz/pull/3) for the separate port. No changes to those files or to mAIth's application.

## Reproduction

Run python3 scripts/profile214_affine_search.py for the finite symbolic search; run lake build and lake env lean Collatz/Profile214Bridge.lean for kernel proof replay.
The dedicated CI checks transitive axioms on the exported bridge theorems.
For independent upstream audit, run bash scripts/audit_principia_214.sh in a network-enabled environment with elan and sufficient RAM/disk. It pins the exact commit, compiles both import closures and prints/checks transitive axioms. The script is not itself a build trace.
