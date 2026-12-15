# Contracting chart pruning with a rebuilt sparse rank

Connects Affine Coalescence Geometry and the M10 generator (Svyable/collatz#43,
head 1e1621ed6402af84f0b763037bd5cd065c4909e9) to Principia's general
SourceRule/Rank interface. Upstream pinned at 11eed2df36508618af4ec2a3df933af752e8d6d2.
No new rank assumptions, no universal callback proof, no historical priority claim.

## Exact reduction

For any request table R with SourceRule and RayBounds K, let C be a Boolean
ray predicate such that every source a+s*t of every C-marked ray has a
positive strictly smaller ordinary orbit companion (possibly asynchronous).
Filter R to R' by not C. For any source n, either a removed request for n
exists, in which case its chart supplies the smaller companion without
using any comparisons at all, or every request for n survives the filter,
in which case apply the original SourceRule with the retained comparisons.
RayBounds restricts by inclusion. Therefore SourceRule R' and RayBounds R' K.
The upstream generic agreement theorem reconstructs induction with
V'(B)=B on sparse Nat.size R', 9*K*B otherwise.
The original binary-length forward test is unchanged.

This proves Collatz iff StepOnPruned, where StepOnPruned is precisely the
same quantified invariant-label callback but on S' and under V' Below.
Do not use previously certified StepOn lemmas under V without checking
their consumed gates against V'. Removed sparse parents may become expensive.
This is an actual logical reduction candidate, not a claim that the new
callback is solved or monotonically easier in all proof systems.

## Five charts from PR #43

The 10 forward-chart rows share four source progressions:
1936287+995328t -> 1033853+531441t (12);
1435839+995328t -> 766646+531441t (12);
1100703+995328t -> 587705+531441t (12);
8074143+5971968t -> 6466609+4782969t (13).
These are already pruned by the original Nat.size forward test for every t,
because their bases have bit lengths exceeding the clocks. Removing them
simplifies the data, not the sparse set.

The mixed chart is 25460763+17915904t ~ 23842543+16777216t.
Clocks 4 and 15 meet at 42965039+30233088t.
Both affine coefficients contract, so every t has a smaller companion.
This removes the original row 18022. Source-pair filtering removes exactly
11 canonical rows total, leaving 18,811, confirmed by independent exact
decode of the pinned blob 0108d682c73b9db1de9806e8955d80de09def9cc.
The decoded TSV digest is checked as well.

## Strict witness, not just a smaller table

For t=0 on row 18022, n=25460763 survives its full 25-step source horizon,
B=15449968522 is an old sparse parent, and no other retained live request
has this parent. An exact independent BigInt scan of all 18,822 rays
verifies this. Over t=0..499, 130 sources survive and 115 parents lose
all surviving requests, checked by exhaustive row lookup at each parent.
No claim about full Residual11 at those parents.
The finite cap k<=1,000,000 has no removed live occurrences and no sparse
set shrinkage (163,727 old and new distinct sparse parents); the first
strict witness has k=107291448.

ChartPrunedStrictWitness.lean implements 295 separate kernel checks on
the actual canonical chunks, plus initialRequests, to certify
S B and not S' B for the first witness. It is deliberately separate from
the generic reduction module, so a computational audit failure does not
invalidate the abstract source-rule lemma.

## Verification boundary

The exact BigInt arithmetic and table scan were executed independently.
The committed Python replay is configured in CI.
Lean source candidates are committed; local Lean unavailable. The pinned
upstream dependencies and the two modules require successful compilation
and named transitive axiom audits before claiming kernel certification.
No changes to active branches or production engine.
