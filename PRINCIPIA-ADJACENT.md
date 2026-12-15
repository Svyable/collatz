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

## Follow-up: sparse transfer falsified; gate-free route (2026-12-10)

PR #6 built successfully, including Collatz.PrincipiaAdjacent, at head
7fc8b79b3d10af096a6249da951a6af1796b0828. The four printed theorem
axiom lists contained only propext, Quot.sound and (for the rank gap)
Classical.choice. [CI run](https://github.com/Svyable/collatz/actions/runs/48488596933).
PR #6 was squash-merged as ce40174cad26b5c425d64a349523133ae67ecae0.

Independent exact-integer decoding of TriplingMersenneSupport.lean at the
upstream pinned commit recovered 18,822 rows and matched the published TSV
SHA-256 43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5.
For j=640, B=2952298 has a live request at zero-based row 1724, t=0,
source 738075. Its first 20 shortcut steps never drop below the source.
B0=276778 has exactly one matching request, row 0, t=1921, source 1107111,
which drops within its bit-length horizon. Thus the proposed unconditional
membership transfer is false, even in the adjacent covered rays.
This is an exact computational falsification, not a Lean-certified upstream
counterexample. Among j<100000, 1842 large parents were sparse, 340 had
sparse small parents, 1502 did not; on the prior adjacent rays: 40 and 230.

Replacement: direct orbit meeting of original profile endpoints, eliminating
the smaller gate entirely. At depth 13, 12 disjoint dyadic rays cover 21 of
8192 residues of j. Two actual sparse large parents in the bounded scan lie
on those rays: j=17587 (B=81044074) and j=24391 (B=112396906).
Their Residual11 membership has not been verified. No strict residual
shrink or novelty relative to upstream is claimed.

Candidate Lean proof module: Collatz/PrincipiaGateFree.lean. Root import
included. Replay via scripts/principia_gate_free.py with a local copy of
the pinned upstream TriplingMersenneSupport.lean. The JS exact integer
replay was executed and hash-checked; the committed Python reimplementation
has not yet been executed independently. CI and printed axiom audit are
required before promoting the new Lean proofs.


## Residual membership resolved and exact-head gate-free audit (follow-up)

Independent targeted BigInt replay against the pinned upstream request table and the residual translation in PR #5 now verifies that j=640 is in Residual11 as well as S. Its k=20502, B=2952298, full clock 22, wallet 15; both forward tests, both bank tests, both full inverse searches, and Class11 are false. The adjacent arms meet synchronously after six steps at 1773380. The only smaller-parent request (k0=1922, B0=276778) drops at step 13 to 886690. Hence the proposed transfer is false on the actual residual and on the original 13-ray union (j=0 mod 64). No universal certificate of that transfer is possible.

The two previously flagged gate-free witnesses also satisfy the translated Residual11 filter: j=17587, B=81044074, full clock 27, wallet 412, request row 4413, source 500271; both profile endpoints meet after 20 steps at 507098. j=24391, B=112396906, full clock 27, wallet 571, request row 4447, source 693807; both profile endpoints meet after 22 steps at 527456. All seven exclusion flags are false on both. These are concrete witnesses of intersection, not a claim of cofinality. The direct uniform gate-free theorem is independently compiled at 31e6742e3914552ccc5488e7bd57767b4723b228, CI run 48489450778 job 148956452622: Collatz.PrincipiaGateFree.profile_of_covered depends only on propext and Quot.sound. The upstream Residual11 reduction and integration of the local theorem into StepOn remain separate certification gates.

Replay: node scripts/principia_residual_gate_witnesses.cjs /path/to/pinned/TriplingMersenneSupport.lean. The newly committed script includes the existing hash-checking decoder; the targeted calculations were executed in an independent BigInt replay, but the committed Node wrapper has not been run separately here. The source translation is computational evidence, not a Lean proof of these residual memberships. No Collatz solution claimed.

Next proof specification: prove StepOn on the union of the rank-paid adjacent class and the gate-free profile class, then restrict Residual11 by that union (correct implication from the smaller residual to unrestricted Collatz). For unpaid adjacent gates require an explicit independent certificate of Q at the smaller parent (direct coalescence, both labels already paid by the large parent's wallet, or a finite acyclic proof DAG of rank-paid gates). Mere numerical parent descent is not sufficient. Do not substitute additional depth enumeration for a uniform proof of the remaining class.

## Collapse of bounded direct-meeting strategy

PR #11 merged; the replacement finite certificate search is not a route to
a uniformly bounded direct-meeting theorem. Define M(n)=n/2 for even n,
(3n-1)/2 for odd n. This is the magnitude of the signed shortcut orbit
starting at -n. If x+m=2q then T(x)+M(m)=q for even x and 3q for odd x.
Consequently x+m divisible by 2^(t+d) implies T^t(x)+M^t(m) divisible by
2^d. This is an exact shadow invariant.

Full family: the negative shadows -6 and -55 have disjoint finite orbits.
Choose k_0=0, k_(n+1)=64 k_n+7. Then 1+9k_n=64^n,
10+144k_n+6=16*64^n and 89+1296k_n+55=144*64^n.
For any horizon N choose n=N+3; both positive orbits shadow their disjoint
negative orbits modulo 8192 for N steps. The negative magnitudes are all
strictly below 8192, so even asynchronous meetings are impossible up to N.

Adjacent subfamily: the negative shadows -406 and -3655 likewise have
disjoint finite orbits; their magnitudes never exceed 6166. Choose j_0=0,
j_(n+1)=64 j_n+49, giving 7+9j_n=7*64^n.
Then 3178+4608j_n+406=3584*64^n and
28601+41472j_n+3655=32256*64^n. The same argument applies.

Candidate Lean statements in Collatz/PrincipiaShadow.lean:
for every N there exists a positive profile instance whose two arms never
meet for any i,j <= N, both for the full profile and for k=22+32j.
The proof uses a general shadow iterate lemma and four finite invariant
sets. This excludes a finite cover by direct forward-meeting certificates
of uniformly bounded lengths over either full progression. It does NOT
exclude an unbounded adaptive algorithm, smaller-parent transports,
rank-paid inverse paths, or eventual coalescence. It has not established
that these shadow instances belong to S or Residual11. Do not extrapolate
the obstruction to the sparse residual. Formal certification pending CI.

Next target: show a rank-paid bridge that escapes the negative-shadow
cylinders, or prove uniform termination of an adaptive transport with a
well-founded rank. Merely increasing a fixed parity-depth is inadequate.

## Cofinal sparse-shadow obstruction (2026-12-10)

PR #16 passed CI and was squash-merged at 244ff069d51f961cff3fc74af77853cbce62cb13.
[CI](https://github.com/Svyable/collatz/actions/runs/48492881058) printed
standard axioms for the shadow lemma and obstruction theorems.

The new result is stronger: the obstruction survives the actual sparse filter
in the adjacent subfamily. At the pinned Principia source commit, decoded
zero-based request rows 7869 and 4431 are respectively
(sourceBase,sourceStride,parentBase,parentStride)
(788527,497664,127741546,80621568) and
(845871,497664,137031274,80621568).
Both satisfy B=162*x+172. Put U=64^h, B=3584*U-406,
j=7*(U-1)/9 and x=(1792*U-289)/81.
For h=142+2187*t (row 7869) or h=241+2187*t (row 4431), t>=0,
the parent is on the stated row with nonnegative integer cofactor:
80621568=4096*19683, 64^2187=1 mod 19683, and B+406 is divisible
by 4096. Direct base congruences hold for h=142 and h=241. Increasing
h by 2187 preserves the parent congruence and positivity.

Exact source trace:
81*x+289=1792*U.
For the first four steps, 81*T^i(x)+c_i=a_i*U, where
(c_i,a_i)=(393,2688),(549,4032),(783,6048),(1134,9072).
Their input parities are odd, odd, odd, odd. The fifth input is even,
and T^5(x)=56*U-7. For any integer a>=1, the following exact block
holds: 8*a-7 -> 12*a-10 -> 6*a-5 -> 9*a-7.
At step 5, 56*U=7*2^(6*h+3). Therefore at least 2*h+1 whole
blocks follow. Block starts grow by replacing a by 9*a/8 while the
available binary precision lasts. The minimum within each block is
at least half its starting shifted magnitude minus 7, hence >=
28*U-7 > x (for these U). The first five steps likewise do not
decrease below x. Since x<32*U, Nat.size x<=6*h+5. The prescribed
prefix covers 6*h+8 steps. This proves survival at the exact
binary-length horizon for every member of both exponent progressions.

The existing shadow proof shows that for any N with N+13<=6*h,
neither profile arm can meet the other at clocks <=N. Thus taking
h=142+2187*N proves no uniform bounded forward-meeting cover even
on S in this adjacent subfamily. The proof of S combines the row
identity from the pinned upstream table with the survival and coordinate
lemmas; the new local Lean theorem is explicitly a row-witness theorem,
not a recompile of the entire upstream table.

At the two base heights h=142 and 241 (864 and 1458 parent bits), both
endpoint forward-wallet tests and both two-block inverse-bank tests
reject in an exact-integer replay. Their k mod19683 are 16668 and 6822,
so neither satisfies the Class11 index congruence. Full binary-horizon
inverse search has NOT been exhausted, and Residual4/Residual11
membership remains undetermined. No rank-paid escape found yet.
New Lean formalization pending CI; no universal Collatz proof claimed.
