# Rank-free gate lifting — PP-0008 × Principia × mAIth

Status: exact arithmetic replay; Lean candidates pending CI. No global Collatz
claim, no assertion of intersection with Residual11, and no claim of novelty
against the complete upstream ledger.

## Mechanism

Let T be the shortcut map, Q(k) the comparison P(10+144k) iff P(89+1296k)
for an arbitrary T-invariant predicate P. For j >= 0:

* T^5(3178+4608j) = 298+432j (the large lower arm reaches the small lower arm).
* T^9(28601+41472j) = 4525+6561j.
* T^4(2681+3888j) = 4526+6561j.

An actual adjacent meeting equates the two upper arms. Thus Q(22+32j)
iff Q(2+3j), with no rank premise. This independently reconstructs the
arithmetic of Principia's [adjacent normal form](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyNormalForm.lean).
The upstream project is credited under Apache-2.0; its reduction is not
imported into this Lean module.

Compose the existing [direct and adjacent certificates](https://github.com/Svyable/collatz/pull/4)
at their pinned commit 21d30e6012b76b2cc0e372524de536979b1e8adf:

| j | proven source gate index | lifted target index | direct meeting |
| --- | --- | --- | --- |
| 1095+2048t | 1239+2048(1+3t) | 35062+65536t | T^20, 31592+59049t |
| 3655+4096t | 2775+4096(2+3t) | 116982+131072t | T^21, 158105+177147t |

Both j families are 7 mod 8. The source gates are unconditional, so these
two lifted rays do not incur sparse-parent debt. They are distinct from the
two original direct rays (even vs odd indices). The direct meeting formulas
are independently replayed by `python3 scripts/replay_gate_lift.py` using
affine coefficients, not sampled trajectories.

## mAIth MasterMinds as a research method

The following existing thinker packs motivate a combined attack, not claims
that their authors worked on this reduction:

* [Gauss](https://github.com/Svyable/maith/blob/main/src/content/thinkers/carl-friedrich-gauss.ts):
  elimination of intermediate variables; solve gate/adjacent congruences to
  compose rays rather than enumerate large integers.
* [Noether](https://github.com/Svyable/maith/blob/main/src/content/thinkers/emmy-noether.ts):
  preserve the invariant predicate as an abstract label, so the transport
  applies to every invariant P rather than just termination.
* [Smale](https://github.com/Svyable/maith/blob/main/src/content/thinkers/stephen-smale.ts):
  symbolic dynamics; represent pairs of parity words by exact affine maps.
* [Shannon](https://github.com/Svyable/maith/blob/main/src/content/thinkers/claude-shannon.ts):
  prefix-tree compression of proof cylinders; coverage must be measured on
  the actual residual, not merely in the ambient dyadic space.
* [Turing](https://github.com/Svyable/maith/blob/main/src/content/thinkers/alan-turing.ts):
  distinguish an executable bridge procedure from its universal termination
  theorem. The general halting theorem does not settle this particular map.

## Next falsifiable target

Let C be the set of gate indices with checked unconditional certificates.
Close C under the operation 2+3j -> 22+32j whenever adjacent coalescence
is certified. Intersect newly lifted cylinders with the exact sparse request
rays, and then test Residual11 at the pinned upstream commit. A sparse rank
callback can use an unconditional gate directly; if only a smaller-parent
conditional proof exists, check rank admissibility separately. An infinite
closure or high density alone does not imply exhaustive coverage.

For PP-0008, try feeding certified M2/R2 witness families into this same
transport relation. Do not equate finite bridge tests with a proof that every
F iteration lands below its origin. Preserve the separate proof tracks.
