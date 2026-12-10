# Principia reactivation / adjacent comparison (2026-12-10)

Status: **source pinned; candidate local lemmas awaiting independent Lean CI; Collatz open.**

Upstream PR [8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8)
head: [11eed2df36508618af4ec2a3df933af752e8d6d2](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2).
The previous no-public-spec blocker is superseded by inspection of the source,
not by an independent build. Keep PP-0008 and Principia provenance distinct.

## Pinned statements

- [OneFamilyReduction](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyReduction.lean):
  `collatz_iff_profile214`: unrestricted positive-integer ReachesOne iff
  every k satisfies ReachesOne(10+144k) iff ReachesOne(89+1296k).
- [OneFamilyStepBridge](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyStepBridge.lean):
  `collatz_iff_stepOn_residual11`: unrestricted Collatz iff StepOn Residual11.
  Residual11 B := Residual4 B ∧ ¬ Class11 B.
- [OneFamilyResidual](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyResidual.lean):
  StepOn R quantifies over every shortcut-invariant P, positive sparse B in R,
  and TriplingAgreementBelowWith V P B, concluding Q P B.
- [TriplingFullHorizonResidual](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/TriplingFullHorizonResidual.lean):
  Residual4 B := test4 (B/144) = false.
- [OneFamilyNormalForm](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/OneFamilyNormalForm.lean):
  adjacent comparison on k=22+32j assuming the comparison at k0=2+3j.

## Independent arithmetic attack

Let Q(k) denote P(10+144k) iff P(89+1296k). The big and small
left arms meet at 149+216j (six and one shortcut steps).
The right arms reach 4525+6561j and 4526+6561j (nine and four steps).
Thus Q(2+3j) plus an adjacent orbit meeting implies Q(22+32j).

The dyadic split enumerates parity-fixed affine forms of both adjacent arms.
It checks equality of both constant and slope, not coincidence at sample points.
Thirteen disjoint rays merge in at most eight steps on each side:
(r, modulus) = (7,8), (5,16), (24,32), (9,32), (0,64), (1,64),
(112,128), (4,128), (17,128), (16,256), (100,256), (246,256), (241,256).
They cover 82/256 parameter residues, leaving 174/256 under this particular
finite-depth search. This is not a proportion of Residual11 and not a claim
of novelty relative to upstream's full certificate collection.

Example: for j=7+8t, the adjacent arms 50452+52488t and 50453+52488t
both reach 18920+19683t in three steps, through EEO and OEE.
No convergence assumption enters the identity.

Candidate Lean file: Collatz/PrincipiaAdjacent.lean; included in the root
import closure. Replay the affine split with scripts/principia_adjacent.py.
The mathematical identities were derived by exact integer arithmetic; Lean
compilation and transitive axiom audit are still required.

## Critical rank mismatch

B = 3178+4608j and B0 = 298+432j satisfy B0 < B, but
B < 1769481 B0 for every j. Therefore the upstream sparse rank pays Q(B0)
only when B0 is itself in S (assuming the rank formula on admitted parents).
Do not claim StepOn on these rays merely from B0 < B. A useful next lemma
is a sparse-membership transfer or another paid gate giving the same label.
Check intersection with S and Residual11 before claiming any strict shrink.

## Certification gates

1. Independently build upstream imports OneFamilyReduction, OneFamilyStepBridge,
   and OneFamilyNormalForm at the pinned SHA, not just its default target.
2. Audit the three named theorems' transitive axioms, including certificate
   checks. Reject sorryAx and custom assumptions. Verify shortcut vs standard
   reachability bridge.
3. Build this repo and inspect its four printed axiom lists.
4. Prove B0 membership or find an alternative gate. Close uncovered cells by a
   uniform invariant or rank descent, not by treating finite coverage as proof.

Nothing in this note certifies either upstream reduction or uniform termination
of the PP-0008 iterated bridge.
