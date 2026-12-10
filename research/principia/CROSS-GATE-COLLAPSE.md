# Collapse: arbitrary earlier sparse gate

2026-12-10. Written/Lean candidate, exact arithmetic replay executed independently, CI certification pending. Upstream SHA 11eed2df36508618af4ec2a3df933af752e8d6d2. This is a reduction of the pinned filter, not a Collatz proof or novelty claim.

## Two-clock and nonsparse payment

Meet64(x,y) means an ordinary shortcut orbit meeting with both clocks <=64 (not necessarily equal). Collapse64(B) is direct Meet64(B,9B-1), or the adjacent normal form with Meet64 on the adjacent operands and either sparse membership of the designated smaller gate or Meet64 on that gate's operands. The latter removes the need for sparse membership. Residual13 = Residual12 ∧ ¬Collapse64.

At the same cap k<=1000000 and 544 live adjacent parents, the union counts at clocks 16/24/32/48/64 are 20/23/28/54/79. At 64, 48 direct and 53 adjacent with paid smaller gate, union 79, all in the translated Residual11; 24 adjacent candidates have nonsparse smaller gate, so are definitely outside the unbounded AdjacentPaid class. 59 additional to the original *bounded* 20, not necessarily 59 additional to the unbounded Residual12. The new ordinary payment route is ultimately an ordinary orbit connection with a longer composite clock; do not claim a new invariant from that alone.

## General gate transport

CrossPaid(B) := ∃ c<B, S(c) ∧ Meet64(B,c) ∧ Meet64(9B-1,9c-1).
At a sparse B, the earlier sparse gate pays Q(P,c) via q_of_sparse_below. Ordinary orbit invariance transfers both operands independently, proving Q(P,B). No adjacent shape or predesignated gate needed. Residual14 = Residual13 ∧ ¬CrossPaid. The exact global conditional equivalence is implemented in AdjacentPaid.lean, pending build.

Strict witness: k=65588, B=9444682; c=7083514 (index 49191). Both S memberships verified by the exact decoded finite request-ray scan. B is outside k≡22 mod32. The exact meetings are:
T^6(B)=T^4(c)=1328159.
T^15(9B-1)=T^13(9c-1)=1891070.
No direct meeting with both clocks <=64 exists for B and 9B-1. All forward checks, bank tests, and full inverse searches fail at original wallet floor(B/196609)=48 and clock 24; Class11 is false by index congruence. Thus this witness lies in Residual13 under the proposed definitions and in CrossPaid. Unlike the expanded adjacent count, strict improvement follows without needing to resolve any unbounded orbit-meeting predicate: B is outside the adjacent domain.

Exploratory graph scan at k<=100000: 20,382 sparse parents. Insert each current pair's ordinary orbit edges, query connectivity before inserting the current gate edge; only earlier sparse gate edges are available. At depth 8 zero hits; depth 16 seven hits (five ordinary-only paths and two paths using earlier gates). The earlier gate indices on the two latter paths were 49191 and 8402. The strict witness above was independently replayed and added to the committed script; the full graph scan is exploratory and not part of CI replay. Next structural target: arbitrary finite paths through multiple earlier gates with bounded ordinary links and explicit strict rank for each gate. Avoid treating higher clock counts as asymptotic progress.

## Certification

Profile214 and adjacent normalization have successful independent target builds and audits at run 48488589546. Residual11 audit was cancelled before the axiom step; no reason for cancellation established. The new Residual13/14 proofs are candidates until the pinned dependency build and independent audit succeed. All source and replay changes are on PR #5; no PP-0008 released or certified engine source changed.
