# Two-gate rank-paid bridge

Pinned source: PrincipiaMathOrg/collatz-low-clocks PR #8, head 11eed2df36508618af4ec2a3df933af752e8d6d2. The canonical table was decoded in exact integer arithmetic. See scripts/principia_gate_free.py for the digest-checked decoder.

## Discovery

Enumerate actual sparse parents <= 20,000,000, ascending. For each parent B insert the first 12 forward edges from each arm B and 9B-1 in a graph. Maintain two disjoint-set structures, ordinary orbit edges alone and those edges plus all strictly earlier sparse gate comparisons. Test connectivity before adding the current gate. Retain a spanning forest for route extraction. 27,198 sparse parents; 689,142 nodes; one gate-dependent connection and no orbit-only connection at that search depth. The graph is a search heuristic: its path, not the connectivity counts, is the proof object.

At B=19,917,514 the two gates are A=4,201,354 and C=6,302,026, with 0<A<C<B. The path alternates orbit equivalences with Q(A), Q(C). The three meetings are 787754 at (11,4), 1121627 at (13,12), 63808013 at (3,11). A source at 295407 survives 19 steps and a source at 553263 survives 20; the latter requests both C and B. Canonical rows 35,87,88 verify all memberships.

## Affine lifting

For t>=0:
B=19917514+6115295232t
A=4201354+1289945088t
C=6302026+1934917632t.

The same words and rank inequalities hold identically. The two source-survival conditions are for 295407+90699264t and 553263+169869312t. In t=0,...,9999 the latter survives 984 times, the former 822 times, both 558 times (exact arithmetic search; not a density theorem). Source survival is necessary for the claimed *witness via these rows*, not for membership via other rows.

## Strict residual point

For the base B, D=25 and floor(B/196609)=101. No endpoint forward iterate up to D is paid, neither endpoint occurs in the first D iterates of any paid start 1..101, and both inverse two-block banks reject. Thus the original symmetric and full-horizon acceptance tests reject. k=(B-10)/144=138316, k mod19683=535, not 12374. Under the pinned upstream definitions this gives a strict Residual11 witness, independently replayed numerically, not yet integrated in upstream Lean. The affine family is conditional, and no assertion is made that all 558 joint survival samples lie in Residual11. This is not a solution of Collatz.

## Status

Lean candidate in Collatz/PrincipiaPaidGates.lean and independent Python replay in scripts/principia_paid_gates.py. CI certification and execution of committed replay pending. The underlying search and pointwise residual check ran in exact integer arithmetic. Next: certify the strict point against the upstream definitions, develop a reusable sparse-gate path checker, and search cofinal affine refinements of the joint survival condition.
