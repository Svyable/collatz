# Pyramid → bridge → clone: live-parent fingerprint

## Status and hypothesis ledger

Source: Samotij-style container proof plan (fingerprint + reconstructible container + size bound).
Target: exact Principia sparse parent comparisons at immutable pin
11eed2df36508618af4ec2a3df933af752e8d6d2; source blob 0108d682c73b9db1de9806e8955d80de09def9cc.
No Sidon counting theorem or hypergraph supersaturation bound is imported.
The exact original Samotij theorem was not identified in the available research record;
this is a proposed restricted transfer, not a literature priority claim.

| Source proof-plan hypothesis | Target counterpart | Evidence/status |
| --- | --- | --- |
| admissible objects | actual S parents, not arbitrary integers | pinned upstream definition; exact finite replay |
| constraints between objects | ordinary orbit paths on BOTH profile arms, allowing swapped arms | existing PaidConnectivity.sound; new collision_transport candidate |
| independent/critical objects | non-diagonal parents with no strictly smaller live parent of the same key | explicit target definition; not all S parents |
| fingerprint | unordered pair of orbit-component representatives | explicit definition; representative reach proof required |
| bounded fibers | one critical parent per key | elementary Lean candidate critical_key_injective |
| reconstructible container | least live parent per non-diagonal key in finite window | exact deterministic finite replay; no global finite bound |
| quantitative smallness | uniform upper bound on critical key count with rank-compatible cover | OPEN, no Sidon count transferred |
| all-child Bellman induction | exact transition certificate and strictly smaller rank for every consumed child | valid logical rule; target transitions still need checking |

## Precise fingerprint

For a map f with an actual ordinary orbit-edge path from each x to f(x),
F(B) is the sorted pair (f(B), f(9B-1)). An identity map is allowed but
does not compress. A diagonal key immediately pays Q(B). Equal keys
transport Q(B) iff Q(C) for every invariant P, even when the arms cross.
If B,C belong to original S and C<B, original V(C)<V(B), so C pays B.
No inference from coalescence of only one arm is permitted.

Critical(live,f,B) means B is live, key is non-diagonal and no smaller live
parent has the same key. Two distinct critical parents cannot collide.
Consequently any finite critical set injects into its fingerprint image.
This is an exact rank-safe fingerprint for a restricted residual class,
conditional on the representative path certificates. It is not a fingerprint
theorem for all live sets and does not show a uniformly small container.

The finite window W_N comprises actual live parents B=10+144k with k<=N.
Construct an undirected graph from the first L steps on both arms of every
B in W_N, and use component representatives (identity outside the graph).
All graph edges are ordinary shortcut edges; a path may go through other
parents' trajectories but never uses a gate as a free edge. Take the
least B in each non-diagonal key. This is an outer container for globally
critical parents within W_N, for the chosen f, because any smaller live
parent of B is also in W_N. Diagonal and duplicate-key exclusions use no
future or higher rank as an induction premise. The graph construction
and actual S enumeration have been replayed in exact BigInt arithmetic;
no formal finite representative map or upstream S proof is claimed.

## Executed finite result

N=10000; 2387 distinct live parents.
L | diagonal | non-diagonal keys | larger duplicates
0 | 0 | 2387 | 0
4 | 0 | 2387 | 0
8 | 0 | 2387 | 0
16 | 2 | 2384 | 1
32 | 244 | 2105 | 38

An explicit crossed-arm collision is B=7642 and C=298:
T^4(B)=T^12(9C-1)=1433 and T^42(9B-1)=T^4(C)=56.
Both are live in the exact finite replay. Thus treating all live parents
as collision-free is false. The 16-step graph can use chains of ordinary
edges beyond a single 16-step direct meeting. No claim of Residual11
incidence for these exclusions or novelty relative to prior coverage.
No large-scale asymptotic estimate follows.

## Next target, not a footnote

For the actual live-parent window and a specified, rank-safe certificate
budget, establish a bound on the number of distinct non-diagonal keys
(or on a stronger multi-gate critical container) that improves on
the live-parent count uniformly. The current fingerprint is exact but
may have nearly singleton fibers. A Sidon container theorem cannot be
cloned until the relevant forbidden configuration, degree/codegree or
supersaturation hypotheses and quantitative target have been established.
The alternative is to falsify the proposed compression class and refine
the representation. No full Collatz solution is claimed.

Lean module uses existing PaidConnectivity and formalizes the generic
collision/exclusion and injective critical-key lemmas; local Lean not
available, dedicated CI needed. The replay is independently reproducible
from the immutable source and checks the decoder digest.
