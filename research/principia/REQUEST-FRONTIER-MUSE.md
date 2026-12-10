# MUSE: exact request-frontier payment

Source: maintainer's contingency proposal; pinned upstream PrincipiaMathOrg/collatz-low-clocks 11eed2df36508618af4ec2a3df933af752e8d6d2. Independent continuation stacked on PR #5. Status: written argument, targeted BigInt replay, Lean candidate awaiting CI; no claim of universal blocker-freeness or a Collatz proof.

## Specification and proof

At sparse B, the ORIGINAL TriplingAgreementBelowWith V P B pays Q(P,c) for every sparse c<B (OneFamilyStepBridge.q_of_sparse_below). BlockingSource(B,n) means n>1, drops n (Nat.size n) n=false, and an actual request r,t with source r t=n and parent r t>=B. Clear(B,N) means no such source through N.

For arbitrary shortcut-invariant P, prove P(n) iff P(1) on 0<n<=N by integer descent. If n>1 and its ordinary drop succeeds, use drops_sound. Otherwise every actual requested parent c is sparse by sparse_of_request and paper_ray_bounds; Clear forces c<B, so its Q is available from the same original Below. Apply sourceRule_paperRequests to obtain a smaller positive representative, then the initial-segment descent lemma. No assumption about a second Below at the smaller parent, no change of rank, no need to evaluate P or assume Collatz. The frontier is a sufficient payment certificate, not a claim that an individual label beyond the first blocker is unpayable.

If both normalized small arms 56+81j and 4526+6561j meet positive integers <=N with Clear(B,N), their P-labels both equal P(1). By the normal form this proves Q at 10+144*(2+3j), even if that parent is outside S. An actual meeting of 4525+6561j and 4526+6561j then proves Q at B=10+144*(22+32j) by OneFamilyNormalForm.adjacent. Meetings allow unequal clocks and backward representatives through a common iterate. This gives StepOn FrontierAdjacent, and ResidualFrontier := Residual11 and not FrontierAdjacent has an equivalent Collatz statement by the existing covered-complement interface. All six named extension theorems have explicit #print axioms and a strict standard-axiom CI allowlist. This is a candidate port, not a certified build.

## Exact blocker test

Decode the pinned physical request rays with the published ordered TSV SHA256 check. The TSV represents parents by indices k, physical parent =10+144k. For a ray (n,s,a,d), source n+s*t, index a+d*t, positive s,d, and original parent index k, enumerate exactly

    max(0,ceil((k-a)/d)) <= t <= floor((N-n)/s).

If N<n skip the ray. Test each resulting source >1 using drops through Nat.size(source) inclusive. This is equivalent to the finite blocker set, not an approximation by a finite union of APs. The exact first blocker can be obtained by increasing N or by keeping the smallest surviving source found while scanning each ray. A missing blocker through N is sufficient; absence on unbounded rays is not assumed. Clear is monotone downward in N and upward in B. The coarse wallet is a special case by paper_ray_bounds: K*N<=B implies Clear(B,N).

## Targeted arithmetic

Independent BigInt ray scan (18,822 decoded rows) gave the following first blockers and first forward representatives in the maximal clear interval (searched to depth 128 only to find witnesses):

| j | B | coarse cap | exact clear cap N | first blocker row,t,source | small left rep (depth,value) | small right rep (depth,value) |
|---:|---:|---:|---:|---|---|---|
| 640 | 2952298 | 15 | 53358 | 58,0,53359 | 0,51896 | 27,49934 |
| 2800 | 12905578 | 65 | 230910 | 56,4,230911 | 0,226856 | 43,196669 |
| 17587 | 81044074 | 412 | 497822 | 5667,0,497823 | 12,253549 | 27,456904 |
| 24391 | 112396906 | 571 | 497822 | 5667,0,497823 | 14,263728 | 12,351637 |

At j=640 both adjacent arms meet after six steps at 1773380. PR #11's independent residual replay gives B in S and Residual11, B0=276778 outside S. The new criterion therefore covers this actual counterexample to universal membership transfer, conditional on verification of the formal port. At j=2800 the adjacent meeting is already rank-paid (PR #5). j=17587 is NOT known to have an adjacent meeting at the prior depth cap, so its paid representatives alone do not establish FrontierAdjacent; j=24391 meets in three steps but is already covered by the gate-free theorem of PR #11. These are not three new disjoint residual classes.

Run `node research/principia/replay-request-frontier.cjs /path/to/pinned/TriplingMersenneSupport.lean`. This committed wrapper checks the digest, both N and N+1, and the exact representative depths. Independent targeted arithmetic was executed; the committed Node wrapper itself has not yet run here. The CI workflow builds the pinned upstream modules then the independent extension and audits six results. No kernel verification of individual Clear or Residual11 memberships yet.

## Remaining high-value obligations

1. Compile RequestFrontier.lean and inspect transitive axiom reports. Reject sorryAx and custom axioms.
2. Formalize the finite ray interval checker, soundness of variable-horizon pruning, and j=640 Clear and residual witness. The present class is existential and not asserted decidable by the unbounded meeting predicate.
3. Seek a uniform theorem paying representatives on the uncovered adjacent cylinders, not more depth enumeration. The exact request-frontier profile (minimal surviving source at or above B) is the central unknown; one cannot replace variable Nat.size pruning by AP membership without proof.
4. Compose with the paid and gate-free classes once their integrations compile. No universal blocker-freeness, cofinality, or termination claim.
