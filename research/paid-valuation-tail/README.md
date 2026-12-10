# Paid-tail compression for the Syracuse survivor tree

## Exact target

Work on the pinned Principia Profile214 comparison at parents B=10+144j.
At sparse B the original Below hypothesis supplies P(x)↔P(1) for any
positive x with **196609 x ≤ B** (OneFamilyStepBridge.labels_of_sparse_below,
Principia sync 11eed2df36508618af4ec2a3df933af752e8d6d2). This is not the
ordinary descent test x<B. The two odd starting arms are B/2 and 9B−1.
A paid path on *each* arm suffices; no pair of equal endpoints is needed.

## Finite exact split at each node

Suppose an arm has already reached the odd affine chart x(u)=a+du,
over parent B(u)=b+eu, where u≥0, a>0 is odd, d even and nonnegative,
b,e>0. Put W=196609. Choose L≥1 with

    W(3a+1) ≤ 2^L b,    3Wd ≤ 2^L e.

Such an L always exists. For each 1≤r<L use the exact valuation child
given by 3x(u)+1≡2^r (mod 2^(r+1)). In that child the shortcut orbit
takes r steps to the odd endpoint (3x(u)+1)/2^r. Keep the remaining
children together as **one tail** 3x(u)+1≡0 (mod 2^L). Every integer
in that tail reaches (3x(u)+1)/2^L after L shortcut steps, and this
positive point is already paid by the two inequalities. It need not
be odd. Each congruence in u reduces by a gcd to an empty set or a
single residue class. Over positive integer charts these children
are exact, disjoint and exhaustive. An infinite count of large
valuations has become at most L children, including one paid tail,
with no bound on the valuation itself.

Dividing a cylinder into finer residues without taking new steps
does not change the orbit slope relative to the parent. This split
is different: the high-valuation case actually executes the new
halvings. It gives finite branching at each node, not finite depth.

At the initial profile root B=10+144j, the first-arm cutoff is 19
and the second-arm cutoff is 23. These two first-step paid tails
are disjoint. Writing x=B/2, their numerators satisfy
54x−2=18(3x+1)−20. If the first numerator is divisible by eight,
the second is 4 modulo 8, so its valuation is exactly 2.
Separate arm continuation is genuinely needed.

## Exact replay through B=334954

Use the finite split, and intersect the two paid affine charts in B.
The replay returns B=334954+Dq, q≥0, D=11141460353568422474092118016.
In shortcut clocks 27 from B/2 and 90 from 9B−1 respectively, the
endpoints are

    1+30257271966902092038144 q,    1+26588814358957503287787 q.

The initial halving makes the first clock 28 from B itself. Both
endpoint inequalities W·endpoint≤B hold across the progression.
Thus each sparse member is paid under the pinned induction contract.
This module does not prove sparse membership across the progression
or claim infinitely many live Residual11 points. It does not certify
the upstream StepOn connection. PR #53 is separate; this engine
does not rely on its argument.

Replay: `node research/paid-valuation-tail/replay.mjs`.
It executes 17,345 checks including 400 representatives of the
compressed tail, checks both affine branches and their intersection,
and uses BigInt throughout. The written partition and tail argument
is general; the finite replay is a check, not its proof.

Local kernel replay used Lean 4.35.0-rc2 and warnings as errors. It checked
the finite-affine payment lemma, the incompatible first-step valuation,
the general reach-and-pay lemma assuming power-of-two divisibility, and
both symbolic trajectories and payment inequalities on the example chart.
See `axioms.txt`. The kernel proof does not cover the congruence solver or
upstream residual membership.
