# Rank-paid adjacent meetings inside the live residual

Date 2026-12-10. Exact finite arithmetic replay completed; independent universal Lean extension candidate submitted to CI, not yet certified at this writing. The underlying profile214 equivalence has independently compiled and passed the corrected axiom audit; residual11 and normalization builds remain separate gates. No modification to certified PP-0008 engine files.

## Source and replay

Upstream commit 11eed2df36508618af4ec2a3df933af752e8d6d2, with the exact source pins in ../PRINCIPIA-214-REACTIVATION.md. The replay decodes all 18,822 request rays from TriplingMersenneSupport.lean. The script additionally checks SHA-256 of the decoded ordered TSV against the published 43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5 digest. The [independent CI replay step](https://github.com/Svyable/collatz/actions/runs/48489259174) completed successfully, including that digest check.

Run from this repository:

    node research/principia/replay-live-residual.cjs /path/to/pinned/upstream/Collatz/Community/Ledger/TriplingMersenneSupport.lean

For every request-ray occurrence with parent index k<=1000000, test source descent through Nat.size(source) inclusive, as in liveRay. A parent is S-live if any occurrence survives. The finite index cap is sufficient to check each smaller gate since 2+3j < 22+32j, and likewise both Class11 gate indices are smaller than their original parent. The residual predicate implements the forwardCheck and bank of TriplingOriginalSymmetricResidual; its shortAncestor is equivalent to full-clock inverse search by reverse_search_eq. The shorter pairSearch clock is subsumed by fullPair. Thus testing extended and fullPair and Class11 is sufficient to implement Residual11. No heuristic truncation of the ancestor tree is used.

Exact counts:
- 1,260,194 ray occurrences in range, 191,819 live occurrences, 163,727 distinct sparse parent indices.
- 544 sparse parents on k=22+32j.
- 107 of these have sparse smaller parent k'=2+3j.
- 20 of those have a synchronous adjacent meeting in at most 16 steps.
- All 20 satisfy the translated Residual11 predicate. The left/right forward checks, one-block banks, full ancestor searches, and Class11 flag are individually false on all 20.

Indices:
89622, 108598, 117270, 212758, 274486, 317974, 375062, 437974, 681142, 696022, 753174, 770230, 780822, 831190, 835094, 836118, 863766, 891414, 929974, 957942.

Example: j=2800, k=89622, B=12905578. Request ray 1724 (zero-based), parameter 5, source 3226395 survives the binary-length test. Smaller k'=8402, B'=1209898, request ray 0 parameter 8401, source 4839591 survives. Both ranks equal their numerical parents, so the smaller Q is paid. At x=4525+6561*2800=18375325, the two adjacent orbits meet after seven steps at 11628137. B's original wallet is 65 and full horizon 24. Both full inverse searches fail, both forward checks fail, both banks fail, and the Class11 flag is false. This supplies an actual finite witness to the translated new class intersecting the old residual, not merely an abstract congruence cylinder.

These are finite witnesses against the particular pinned residual filter. They are not evidence that the corresponding integers are unknown to ordinary computational Collatz verification, or that the new class has positive asymptotic density. No novelty claim against all other Principia ledger work.

## Universal criterion

AdjacentPaid.lean defines the class of B=10+144*(22+32*j) with S(10+144*(2+3*j)) and a meeting of the two adjacent shortcut orbits, allowing arbitrary (possibly unequal) clocks a,b. For every invariant predicate P, the earlier sparse parent is paid by q_of_sparse_below. A meeting equates the adjacent labels. OneFamilyNormalForm.adjacent transports that equality to Q(P,B). Hence the proposed Lean theorem adjacent_paid_step proves StepOn AdjacentPaid. The proposed Residual12 := Residual11 ∧ ¬AdjacentPaid removes this class, and collatz_iff_stepOn_residual12 retains the unrestricted conjecture in the correct logical direction.

The replay witnesses use only synchronous clocks <=16; the universal criterion permits more. The unbounded meeting predicate is not asserted decidable. A bounded version is an immediate subset of the general class, and is the useful effective filter for search. The main mathematical open target remains StepOn Residual12, conditional on successful verification of the extension and upstream dependencies.

## Verification gate

New workflow: .github/workflows/principia-adjacent.yml. The finite replay and source digest step have passed; the explicit upstream dependency build and independent Lean extension/axiom audit have not yet completed. Do not promote the new theorem to certified status without successful build logs and transitive axiom output. See run 48489259174. The independently corrected profile214 audit passed at run 48488589546, job 148953563722. Other audit jobs pending at writing.

Next leverage: widen gate-payment criteria beyond S-membership using direct bridge witnesses for the smaller Q, or a different payable gate; measure only overlap with the actual remaining filter. For structural leverage seek an infinite parameterized S-live family, not merely a larger finite scan.

## Initial cofinal-source search (negative)

Tested the restricted mechanism in which both live request sources have simultaneous long INITIAL odd runs. Write the original source on a ray (n,s,k,d) as n+s*(22+32*j-k)/d, and the smaller source on (n',s',k',d') as n'+s'*(2+3*j-k')/d'. For their +1 shifts to be proportional, the respective rational j-offsets must coincide:

    (22*s+d*(n+1)-s*k)/(32*s)
    = (2*s'+d'*(n'+1)-s'*k')/(3*s').

Among rays with compatible individual linear index congruences, 74 common reduced offsets have 72,101 candidate ordered ray pairs. Restricting to odd denominators and to the j residue modulo 2^16 that would be forced by simultaneous 2^40 divisibility of q*j+p for common offset p/q, and requiring a synchronous adjacent meeting within 16, leaves 9 offsets and 10,581 ordered pairs. None admits the two ray-index congruences together with q*j+p=0 mod 2^40 (CRT). This rules out this narrow odd-denominator proportional-shift mechanism at the tested clock, not every cofinal family or even every long-climb construction. The counts were obtained by exact BigInt arithmetic on the decoded rays; this exploratory sub-search is not part of the CI replay. Next attack: permit short fixed parity prefixes before the long climbs, or use different gate-payment mechanisms. No cofinal live-residual claim.
