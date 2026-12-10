# One pinned Residual11 survivor and a longer payment

This follows the row 12172 no-uniform-forward-clock family in
[the previous packet](../sparse-upper-clock/README.md), not the row 6148
family in PR #64 or the finite witnesses in PR #53. Pin Principia sync
commit [11eed2d](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2).
The exact paid budget is W=196609.

The e=34 parent B=5090331610, k=35349525, appears on packed request row
12172 at t=34520, source 2^34−1. The packed row is decoded and hash-checked
by the previous packet. The first 34 shortcut steps do not go below
that source; the upstream sparse rule then gives S(B). The profile
index is 18540 mod 19683, not 12374, so Class11(B) is false regardless
of its gate predicates.

For every n, 2(T(n)+1) ≤ 3(n+1). If 0<y≤B/W=25890,
then after at most 33 steps T^h(y)+1≤(3/2)^33·25891<6B.
In particular neither U=9B−1 nor Z=6B−1 can be reached from a paid
source within this horizon. Here B.log2+1=33: this kills the short
ancestor test at U in both test4 branches that use it, including
fullPair, and the shorter clock cannot help. It also kills the upper
bank: its h≤(B+1).log2=32 initial odd steps would have to reach
2^d Z≥ Z. The actual upper orbit has no paid point through clock 33.
Every disjunct of test4 is therefore false on its upper condition;
no inference about the lower test is needed. Together these show
S(B) and Residual11(B) by translation into the pinned definitions.

The built-in filters miss the parent, but the original wallet still
pays it: T^94(B)=20500 and T^261(U)=13724 are both affordable. Hence
the exact pinned StepOn callback at this parent follows from the
same sparse Below labels used in upstream outside_r4_step, now with
the two longer clocks. This does not assume Collatz at any new
parent, nor require the two arms to meet directly. Upstream S,
Residual11, and StepOn adapters are written proof against pinned
source, not imported into this standalone build.

A symbolic next reduction holds on the entire family e≥196:
all parents ((2^(e+3)−2)/27) from e=34+162j with j≥1 are congruent
to the e=196 parent mod 2^81 since 27 is odd. They are increasing.
The lower arm has a uniform wallet payment at clock 81. The Lean
proof checks the base and the progression, using the parity
translation rule at each step (40 odd steps in the base prefix).
This leaves the upper arm as the substantive uniform target. In
a separate bounded scan of 21 exponents through 3274 both arms
paid within 20000 steps; this is not a uniform upper bound or
cofinal Residual11 membership.

## Reproduce
- Lean v4.35.0-rc2: `lean -DwarningAsError=true ResidualWitness.lean`.
  Seven named axiom checks are printed, no custom axioms or admissions.
- `node replay.mjs` independently checks the finite witness and
  exhausts all 880,260 affordable-source/clock pairs plus 1,089
  upper-bank pairs.
- The prior packet pins the packed request data. No upstream edit,
  no claim of full residual coverage, and no unconditional Collatz proof.
