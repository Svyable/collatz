# Boundary flux: an exact two-scale bridge for Collatz (2026-12-10)

Status: new local research definitions and proof candidates, awaiting Lean CI. This is a reformulation/linearization and a proof-search interface, not a proof of Collatz. No claim of novelty in the mathematical literature. Motivated by the definition-first strategy reported in Alpöge's December 7 announcement (the announced new definitions themselves are not public). Independent of Principia's proof validity.

## Definitions and theorems

Let T be the shortcut map. An orbit label f:N→Z is invariant when f(T(n))=f(n). Its boundary flux is D(n)=f(n+1)-f(n). The exact necessary AND sufficient equations are

- D(2n)+D(2n+1)=D(n).
- D(3n+2)+D(3n+3)+D(3n+4)=D(2n+1)+D(2n+2).

Necessity: telescope the adjacent differences and use f(2n)=f(n), f(2n+1)=f(3n+2). Sufficiency: integrate F(0)=0, F(n+1)=F(n)+D(n). Induct on n using the dyadic law to show F(2n)=F(n); use the triadic law and F(1)=F(2) to show F(2n+1)=F(3n+2). Thus F is invariant and its difference is D. Conversely integration recovers any f up to f(0). This is an exact linear cochain model, not a probabilistic approximation.

Zero at index 0 is NOT required; the isolated zero orbit may have a different label. Collatz is equivalent to all fluxes vanishing at positive indices. Forward: any invariant primitive must be constant on positive integers if every orbit reaches 1. Reverse: use the indicator of reachesOne; it is invariant (including at 1) and nonconstant on positive integers iff Collatz fails. The proof candidates implement both directions with no external assumptions.

## Exact rank-safe bridge

For every B>0, T²(4B)=B and T²(4B−1)=9B−1. Hence
D(4B−1)=f(B)−f(9B−1).
In particular the profile214 comparison is equivalent to D(39+576k)=0 for all k, with no smaller-parent comparison hypothesis. This does NOT solve the profile. It translates its endpoints to a single different adjacent edge, independent of the previously considered 4525+6561j adjacent subfamily.

For an arbitrary sparse set S, residual R and rank V, define a flux step as: for every conserved D and positive B in S∩R, if D(4c−1)=0 for every positive c≡10 mod144 with V(c)<V(B), then D(4B−1)=0. This is equivalent to the all-invariant-predicate step under the identical rank assumptions. For one direction choose indicator of the predicate; for the other choose the predicate "integrated flux equals its value at B". The theorem ranked_step_iff is local and generic. Instantiating it with Principia's exact V, S, R needs a checked adapter and the upstream reduction audit; no dependency is imported here.

This is the concrete bridge to [Principia PR #8](https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8) (pinned 11eed2df36508618af4ec2a3df933af752e8d6d2). Every certified PP-0008 meeting supplies another vanishing difference or telescoped interval sum. A rank-admissible smaller gate supplies a zero coordinate; the 196609 wallet label bound supplies prefix/interval sum constraints. Never use an unpaid gate.

## Linear proof search and limitations

The rows above define a sparse integer linear operator. Finite signed row combinations yielding a target unit vector prove an integer flux vanishes. Alternatively reduce the rows over F2 for indicator labels only: a unit row proves endpoint equality modulo 2 and hence equality of their 0/1 labels. This distinction is essential: a modular certificate does not prove a general integer flux is zero. The finite Python tool tracks the XOR provenance and replays each reported target certificate. Independent arithmetic baseline (non-provenance prototype): maximum index 4096, row rank 3413, k=0 forced; 16384, rank 13653, k in {0,1,2,3,4,6}; 65536, rank 54613, 16 of 114 in-range k forced. Finite elimination alone can be equivalent to finite graph connectivity, and cannot overcome the established no-uniform-bounded-meeting obstruction by magic. Treat results as search and seek symbolic families of certificates; no density inference.

A nonzero positive edge must have a nonzero dyadic child; iterating gives nonzero edges arbitrarily far out. Thus no nonzero counterexample flux has finite positive support. This is a constraint, not a rigidity proof. The important open target is to exploit the interaction of the dyadic and triadic conservation equations on a flux with a bounded 0/1 primitive, together with exact rank-gated vanishing edges. A global norm contraction, no-nonzero-conserved-bounded-primitive theorem, or a uniform symbolic elimination certificate on the profile edges would change the outcome. Do not assume any of these.

## Reproduce

- lake build (imports Collatz.Flux and reports transitive axioms for the exact equivalences).
- python3 scripts/flux_elimination.py --self-test --show-certificate 0
- python3 scripts/flux_elimination.py --max-index 16384

CI must pass before describing any Lean theorem as certified. The integer flux model, generic rank interface and F2 search are distinct deliverables; no public conjecture is closed.
