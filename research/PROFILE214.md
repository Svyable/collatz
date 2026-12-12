# Profile214 affine meeting sweep (December 10, 2026)

Status: proof candidates; independent Lean CI required. Not a Collatz proof. No claim of novelty relative to the complete Principia corpus. Upstream [PR #8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8), pinned commit `11eed2df36508618af4ec2a3df933af752e8d6d2`: OneFamilyReduction, OneFamilyNormalForm, OneFamilyStepBridge, OneFamilyResidual, TriplingFullHorizonResidual (all under Collatz/Community/Ledger).

Method: represent an affine ray by (a,b) meaning a+b*t. A uniform parity step is available iff b is even; if a is even map to (a/2,b/2), otherwise ((3a+1)/2,3b/2). Stop at odd b. Compare exact affine pairs in both paths. Enumerate dyadic residues from depth zero upward, skipping descendants of previous meeting leaves. A meeting transfers every shortcut-invariant predicate, not merely termination. Lean arithmetic independently checks each edge. Coverage is only of the specified residue parameter, not of the sparse residual S.

| Family | Residue | Modulus | Steps L/R | Meeting a+b*t |
|---|---:|---:|---:|---|
| adjacent | 7 | 8 | 3/3 | 18920 + 19683t |
| adjacent | 5 | 16 | 4/4 | 20999 + 59049t |
| adjacent | 9 | 32 | 5/5 | 53642 + 177147t |
| adjacent | 24 | 32 | 5/5 | 45560 + 59049t |
| adjacent | 0 | 64 | 6/6 | 1910 + 177147t |
| adjacent | 1 | 64 | 6/6 | 14033 + 531441t |
| adjacent | 4 | 128 | 7/7 | 6491 + 177147t |
| adjacent | 17 | 128 | 7/7 | 220340 + 1594323t |
| adjacent | 112 | 128 | 7/7 | 467876 + 531441t |
| adjacent | 16 | 256 | 8/8 | 103943 + 1594323t |
| adjacent | 100 | 256 | 8/8 | 209027 + 531441t |
| adjacent | 241 | 256 | 8/8 | 4515608 + 4782969t |
| adjacent | 246 | 256 | 8/8 | 170705 + 177147t |
| profile | 1239 | 2048 | 15/15 | 11909 + 19683t |
| profile | 2775 | 4096 | 16/16 | 40007 + 59049t |

Adjacent j: 13 disjoint rays, 82/256 depth-eight residues. Profile k: 2 disjoint rays, 3/4096 depth-twelve residues. Direct profile rows prove Q without rank assumptions (hence apply if the parent is sparse). Adjacent rows imply the original comparison at k=22+32j ONLY if the comparison at k0=2+3j is available. Under the sparse rank, V(c)=c on S and V(c)=1769481*c otherwise, so c<B alone does not justify that premise. For these parents c=298+432j, B=3178+4608j, the cheap window cannot pay c: 1769481*c>B for all j. Thus require S(c) or an independent comparison certificate. Do not count these adjacent rows as discharged Residual11 classes without the membership/payment proof.

Residual11 = Residual4 ∧ ¬Class11; Residual4(B) := test4(B/144)=false; test4 = symmetric test OR fullPair. Class11 requires B=10+144*(12374+19683*t) and BOTH gateA(t), gateB(t) in S. StepOn quantifies over all shortcut-invariant predicates at positive sparse B and assumes comparisons strictly below V(B). Upstream statements inspected, not independently compiled here. Next target: prove rank-admissible transport for a cofinal portion of the adjacent residual, or prove exact residual membership for direct meeting rays and exclude their contribution. Do not infer universal termination from finite residue coverage.

## Reproduction

Run `python3 scripts/profile214_affine_sweep.py --self-test` to replay the exact affine search. The separate upstream-audit workflow checks the pinned external commit under its own Lean/Mathlib versions; its result is independent of the local proof-candidate build. A resource failure leaves certification unverified.

Exact sparse membership: S(c) iff some request ray r and cofactor t satisfy positive parentStride, parent(r,t)=c, c mod 144=10, and drops(source(r,t), Nat.size(source(r,t)), source(r,t))=false. The drop test checks all iterates from zero through the bit-length budget inclusive. See upstream TriplingOneFamilySparseRequests.sparse_iff and TriplingMersenneSupport.S. No inference about S follows from an affine meeting alone.
