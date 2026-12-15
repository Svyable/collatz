# Aligned sparse-row wallet detour (2026-12-10)

Status: new written arithmetic proof; exact replay; not kernel-certified.
Scope: Principia Profile214/Residual11, using the original rank wallet. No
full Collatz solution, no claim that all members of the infinite family
remain in Residual11, and no upstream submission.

## Exact target and dependencies

Let T(x)=x/2 for even x and (3x+1)/2 for odd x. Let B=10+144k and
U=9B-1. For every T-invariant predicate P, prove P(B) iff P(U) under
the original sparse-rank induction premises, without requiring the
smaller adjacent gate to be sparse. The existing wallet interface
(labels_of_sparse_below) pays every positive z with 196609*z <= B.
This note constructs two such labels. The adapter to the upstream
Lean interface remains to be kernel checked.

The previous gate-transfer falsification at j=640 is respected. The
work here is separate from PR #11's fixed affine rays: it constructs
an unbounded family with no uniformly bounded two-clock direct meeting.
The existing pinned request-table decoder gives the following rows
(zero-based row numbers, source base and stride, k base and stride):
  6148: 563199,497664,1779990,1572864
  6150: 729087,497664,2304278,1572864
  6152: 894975,497664,2828566,1572864
These rows were independently re-decoded in this attack. The replay
below pins these five-tuples; it does not itself re-decode the full table.

## 1. Exact consecutive-label reduction

On k=22+32j put L=56+81j, B=3178+4608j and U=9B-1.
Then 9B=512L-70. Direct legal parity words give
  T^9(B)=L                 (EOEEEEOEE)
  T^9(U)=81L-11            (OEOOEOEEE).
For 32 | L the word OEEEE on 81L-11 gives 243L/32-1,
which is also T^5(L-1) by five odd steps. Thus
  T^14(U)=T^5(L-1).
All invariant labels satisfy (P(B) iff P(U)) iff (P(L) iff P(L-1)).
The first two words follow by applying the affine updates to the
displayed j-progressions; their parities hold identically.

## 2. An explicit mixed inverse detour

Require 256L = 323 (mod 3^34) and take L sufficiently large.
Set v=(256L-323)/3^34 and y=2^32*v-1. The first 32 steps are odd,
giving x=3^32*v-1=(256L-332)/9. The equation 9x=256L-332 gives
x=20 (mod 256). The legal eight-step word EEOEEEOE has affine
action (9x+76)/256 (check the representative 20); hence
T^40(y)=L-1 and T^45(y)=T^14(U).
The exact inequality (256/9)*(2/3)^32 < 1/4096 gives y<L/4096.
For L>=2, B>=50L, and 196609<50*4096. Thus y is affordable.
If L=2^s*u, the label u=T^(9+s)(B) is affordable for s>=12.
Positivity is automatic in the large family below.
Composing the orbit labels and the two original-wallet payments
proves the target for any sparse B in this family.

## 3. Actual live sparse parents, with no fixed-clock direct meeting

Use row 6148, whose exact relationship is L=8(n+1), with
n=563199+497664t, k=1779990+1572864t. Here
8*497664=2^14*243 and 8*(563199+1)=137 (mod 243).

For each integer s>=120 take u to be the unique odd positive representative
in [1,2*3^34] of 323*(256*2^s)^(-1) modulo 3^34, and put L=2^s*u.
The residue of 323/256 modulo 243 is 137. Consequently L satisfies
the original row congruence modulo 2^14*243, so t=(L/8-1-563199)/
497664 is a nonnegative integer and B is exactly the row parent.
This is an explicit construction, not a bounded search.

Write r=s-3. Its source is n=2^r*u-1 and has r initial odd steps.
Since 2*3^34<2^55, its bit length is at most r+55.
After the odd run, the remaining <=55 steps each decrease by at
most a factor 2. Because 3^117 >= 2^172, for all r>=117 we have
3^r>=2^(r+55). Every iterate through the source bit-length horizon
is therefore >=n. This is precisely the source-survival witness
for membership in S under the pinned definition.

For i,j<=K with K+5<s, B and U cannot meet at those clocks.
If they met, applying 14 more steps to both sides would give
T^(i+5)(L)=T^(j+5)(L-1). The former is even and the latter odd,
because i+5,j+5<s. Contradiction. This handles independent clocks,
not just synchronized clocks.

The upper endpoint does not hit the original wallet during its
forward-check horizon H=bitlength(B). Indeed H<=s+61. Through the
first 14 steps T^h(U)>=U/2^14>=B/2048. Then it follows the odd
climb of L-1 until clock s+9, increasing throughout. After that
there are at most 52 steps remaining in H. The inequality
3^120>=2^179 gives (3^s*u-1)/2^52 >=64L>B for s>=120.
The lower endpoint, by contrast, pays at clock 21 by reaching L/4096.
The new 45-step ancestor of the upper orbit's clock-14 point need
not be an ancestor of U itself. This is why this detour is not the
same as the upstream endpoint ancestor search.

Important limitation: the upper forward test alone is insufficient
to certify Residual11. We do NOT establish absence of its upper
bank or bounded endpoint ancestors for the entire infinite family.
Those tests remain the next structural task. The result proves an
infinite family of actual sparse parents admitting wallet comparison
despite arbitrarily large direct-meeting clock lower bounds.

## 4. Three separate finite live Residual11 witnesses

Row 6148 t=1, row 6150 t=0, and row 6152 t=0 yield:
row | j | B | H | cap | lower paid clock/value | upper paid clock/value
6148 | 104776 | 482810986 | 29 | 2455 | 21/2072 | 97/2188
6150 | 72008 | 331816042 | 29 | 1687 | 21/1424 | 118/1144
6152 | 88392 | 407313514 | 29 | 2071 | 21/1748 | 89/1945

All three sources survive through their bit lengths. For all three
the upper forward and upper bank flags are false, exhaustive search
from every affordable positive source at all clocks 0..H finds no
ancestor of U, and k is outside the Class11 congruence. These
sufficient negatives imply Residual11 under the pinned definition
(the left forward flag is true). The same original wallet pays both
labels at the displayed longer clocks. These are three finite
residual witnesses for the consecutive-label reduction, NOT three
instances of the ternary detour congruence, and no novelty relative
to every concurrent certificate is asserted.

## 5. Verification and remaining gap

Run python3 research/aligned-row-wallet-detour/replay.py.
Observed: 121 cofinal-family valuation regressions (s=120..240),
all passing; 186390 exact affordable-source forward checks for the
three finite witnesses. Finite replay corroborates, but does not
replace, the arbitrary-s proof. The local environment has no Lean;
no kernel proof or transitive axiom audit is claimed. No universal
StepOn or Collatz conclusion follows.

Next decisive target: prove that an infinite subfamily of the
explicit aligned-row construction survives the original upper bank
and full endpoint-ancestor filters, or replace the fixed ternary
congruence by a uniform input-dependent inverse-detour chooser.
Do not count a sparse parent alone as a residual parent. No
modification of existing Lean modules or certification workflows.
