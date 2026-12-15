# Mixed obstruction: unique live request ray and rank-paid escape

Source: PrincipiaMathOrg/collatz-low-clocks commit 11eed2df36508618af4ec2a3df933af752e8d6d2,
Collatz/Community/Ledger/TriplingMersenneSupport.lean, blob 0108d682c73b9db1de9806e8955d80de09def9cc.
Status: written universal arithmetic argument; Lean candidates awaiting verification.
No claim of complete Residual11 membership, strict residual shrinkage, historical novelty or a Collatz proof.

## Pullback

For source n=a+st, CRT gives H_L compatibility iff
2^min(L,v2(s)) divides a+1 and 3^min(L,v3(s)) divides a.
The compatible counts for L=0..9 are 18822,11276,3783,393,13,8,5,3,2,1.
The unique persistent compatible ray is zero-based row 41: (a,s,k,d)=(68607,41472,6776,4096).
Its source n=68607+41472t and physical parent B=975754+589824t satisfy 9B=90+128n.
All four numbers have been independently decoded from the pinned source.
These are raw congruence compatibility counts, not counts of live rays at a finite height.

The row is genuinely live arbitrarily close to the mixed point. For any positive integer q,
n=2^(54q)-1 belongs to the row: 2^(54q) is divisible by 512 and is 1 mod 81.
The CRT class of n+1 is 68608 mod 41472, and n>=68607.
The source takes 54q odd steps and does not fall below itself in its full binary-length horizon,
so its request survives and B belongs to S. By the elementary lifting law
3^j | 2^(2*3^(j-1))-1 (induct by cubing), these live sources approach (-1,0)
at arbitrarily large simultaneous dyadic/ternary depths. The exponents can be immense;
this is a written construction, not a finite experiment on those enormous integers.

## Universal rank-paid escape

On the entire row, T^6(B)=2(n+1) and T^10(9B-1)=T^3(n).
Thus Q(P,B) iff P(n+1) iff P(n), with the inner equivalence parenthesized.
Write n=2^r*u-1, u odd, r>=14 and 3^r*u=1 mod4.
PP-0008's companion identity (reproved from the all-odd climb) gives n ~ m=(n-1)/2:
T^(r+2)(n)=T^(r+1)(m)=(3^r*u-1)/4.
If n=3^j*v, v>0, the inverse ladder y_j=2^j*v-1 satisfies
T^(j+1)(y_j)=m. No assumption of convergence is used.

At j=24, 9*196609*2^24 <= 128*3^24, and
9*196609 < 128*2^14. Hence 196609*y_24<=B and 196609*u<=B.
The original sparse Below pays P(u) iff P(1) and P(y_24) iff P(1)
via OneFamilyStepBridge.labels_of_sparse_below. Since n+1 ~ u and n ~ y_24,
Q(P,B) follows. This is a StepOn class conditional on the pinned upstream rank lemma.
The class is defined by row membership, r>=14, g>=2, and 3^24|n.
In particular, choose r=2*3^max(23,L-1)*q, with r>=L and q>=1.
Then Mersenne sources are live, r even, u=1, 3^24|n, and lie in H_L.
Thus there are cofinal live sources approaching the mixed point for which the ORIGINAL wallet
pays the gate. The contraction uses variable clocks (r grows), so this does not imply a
fixed-clock ranked atlas covers the profinite point itself. No new rank is introduced.

## Concrete replay

t=315329254138; n=13077334827679743; B=185988761993667466.
Source survives all 54 shortcut steps of its binary-length horizon.
r=14, u=798177174541, y_24=776835432447, m=6538667413839871.
Original cap floor(B/196609)=945982950900, so both representatives are paid.
T^21(B)=u, T^10(9B-1)=T^3(n), T^16(n)=T^15(m)=954414170584298057,
and T^25(y_24)=m. Exact BigInt replay passed.
No independent verification of the complete Residual11 filter at this witness.
The lower endpoint is already forward-paid at clock 21; the upper endpoint does not
hit the cap by clock 58. Other upstream routes may cover it.

## Formalization

Collatz/Row41RankEscape.lean contains fixed affine rows, arbitrary odd and even
runs, companion transport, inverse ladder, wallet inequalities and row41_escape.
The last theorem explicitly accepts the paid-label contract; it does not assume a
universal theorem or import unverified upstream reductions. The external adapter
and full request-ray decoding remain distinct verification obligations.
The mixed obstruction PR #37 dedicated kernel run failed; this work does not depend
on that Lean module or claim its certification.
