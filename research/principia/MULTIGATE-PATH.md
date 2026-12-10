# Multi-gate closure: arbitrary finite paid paths

Pinned upstream: 11eed2df36508618af4ec2a3df933af752e8d6d2. Stacked on PR #5 at 3149f9cadad762287d7132f284c84f3834727c47. Not a proof of Collatz. Lean candidates await the dedicated kernel/axiom workflow.

## New proof interface

The graph at original sparse parent B has ordinary orbit-meeting edges (both clocks ≤ H), plus forward and reverse Q(c) edges for any sparse c<B. Every edge preserves any shortcut-invariant P under the ORIGINAL rank-below hypothesis at B. Finite paths compose; no bound on path length is assumed. If B and 9B-1 are connected then Step at B holds. The generic shrink theorem composes with any proved residual complement, including proposed Residual14 when that complement is certified. This is not the adjacent-only recursive gate grammar of PR #15.

The finite search uses a DSU of endpoint vertices, connecting each pair of bounded orbit prefixes that share a vertex, then querying connectivity BEFORE inserting the current sparse gate edge. Ordinary links may pass through any positive integer; only actual gate edges must be sparse and smaller. At depth 24 and k≤100000 the endpoint forest returned 235 covered roots, 136 paths in that particular forest using at least two earlier gates. These are exploratory counts, not minimal gate counts or certified residual intersections.

## Strict incremental finite witness (translated residual)

k=6580, B=947530, 9B-1=8527769. Root comes from initial request ray 1, t=11, source 88831. Three earlier sparse gates are c=71146 (k=494), 730 (k=5), 7354 (k=51), all from initial ray 0, t=493,4,50; source values 284583,2919,29415. The 16-edge path in Lean has thirteen ordinary meetings with clocks ≤24 and three paid gate steps. Independent exact search found no direct meeting with clocks ≤64, and no earlier sparse c satisfying the two forward-oriented CrossPaid64 meetings. The root is outside k=22 mod32. The translated upstream residual filter is true; the Node script checks this and exhaustive finite CrossPaid64 exclusion over all earlier sparse gates. This is a strict witness relative to the translated Residual14, not yet a Lean-certified Residual14 membership. No claim that three is the minimum number of gates, or that no longer single-gate path exists.

## Symbolic lift of prior PR #5 witness

For u=13+512t, B=10+576u and C=10+432u:
T^6(B)=T^4(C)=1055+41472t;
T^15(9B-1)=T^13(9C-1)=1502+59049t.
These four identities extend the previously known numerical witness k=65588 to a full affine ray; the smaller gate still has to be sparse. Both specific request rays are compatible at t=32 mod2187 (intersection of their arithmetic congruences), but simultaneous prefix survival has not been proved infinitely often. Do not claim a positive-density reduction of the sparse residual.

## Next attack

Contract the ordinary orbit-meeting components before adding gate edges, then search for a universal well-founded connection or a rigorously isolated residual component. A finite graph census cannot prove global coverage. Use mAIth concept transfer: graph connectivity (Dijkstra/union-find), invariance (Noether), well-founded induction (Turing), and exact certificate checking (Lean). No assumption of Collatz termination in the path proof.

## Verification

Run node research/principia/replay-multigate-path.cjs <pinned TriplingMersenneSupport.lean>. The decoder checks the known SHA256 of all 18822 decoded rays; replay uses BigInt. Dedicated CI builds the upstream StepBridge closure, compiles MultiGatePath.lean and checks transitive axioms. Exact upstream residual membership and no-CrossPaid64 exclusion are still computational here. The workflow is not itself an executed Lean trace.
