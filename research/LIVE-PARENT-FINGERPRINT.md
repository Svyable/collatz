# Pyramid → bridge → clone: live-parent fingerprint obligation

**Transfer rule:** a clone inherits the proof plan, never the proof status. Every clone must record its source statement and revision, exact map into the destination problem, the hypotheses that cross, the hypotheses still to prove, and fresh certification. Do not promote an analogy, a finite replay, a conditional reduction or a previous source certificate into a destination theorem.

Canonical operating standard: Svyable/formal-conjectures main AGENTS.md blob 45b838c2db91db075136deffb4e611bf683f4241. Full target: Collatz/Engine.lean blob 369706ff472f0f4aab23566c465cadc1a794033e, collatzConjecture (every positive n reaches 1). Relevant concurrent work: #58 ranked gate elimination, #59 orbit quotient, #62 rebuilt sparse rank, #64 live residual detours. This isolated note does not change their ranks or claim ownership of their pending proofs.

## Transfer ledger

All-child Bellman plan: an action's exact destination set and sound local implication, together with a strict decrease in rank for **every** destination, imply global discharge by well-founded induction. The induction argument crosses. An exact destination cover, actual child validity, rank inequalities, base discharge and uniform existence of the actions must be supplied separately in any arithmetic clone. An existential winning path is not sufficient.

Samotij/Sidon container plan: encode an admissible family by a small fingerprint plus a deterministically recoverable container, then count possible fingerprints and container contents. This is a proof plan, not a transferred Sidon theorem. The exact Collatz live-parent family, the incompatibility relation justified by sound paid gates, an encoding/decoding invariant, the quantitative fingerprint and container bounds, and the connection to the original rank obligation are not proved by that analogy.

Backwards skeleton: unrestricted Collatz <- actual ranked callback <- admissible all-child action cover <- verified arithmetic transition and strict ranks. A container counting argument may help supply the action cover only with a further deterministic implication, not from sparsity alone. The bounded target of this cycle is to test a specific tempting fingerprint (request row, parent difference) for injectivity on actual request-row sources passing the binary-length survival test.

## Exact collision

Use the first two canonical rows as transcribed in the replay of #62 (head 0a4b9a04fc9088c7b6595f3d0737a0f0b4ca1784, replay-chart-pruning.py). The source/parent pairs are

    n_0(t)=615+576t,       B_0(t)=154+144t,
    n_1(t)=12799+6912t,    B_1(t)=136522+73728t.

Here LiveSource(n) means no positive strict descent in the first bit_length(n) shortcut steps. This is the finite test, not a nontermination assertion. On row zero t=0,1,16,17 all pass; parents are 154,298,2458,2602. Thus the two disjoint pairs (154,2458) and (298,2602) have equal difference 2304 on the same row. The proposed decoder using only (row,difference) cannot reconstruct both. The same failure occurs on row one: t=0,1,16,17 all pass.

Exact Python and independent BigInt replay at t=0..499: row zero 163 passing sources and 92 pairs of cofactor gap 16; row one 356 passing sources and 264 such pairs. Any injective augmentation of (row,difference) on those row-one pairs must distinguish at least 264 possibilities in that fiber (at least 9 fixed-length binary bits). This is a finite lower bound on a particular code, not an asymptotic lower bound on all fingerprints. Adding the left cofactor yields exact reconstruction (B(t),B(t+h)), but supplies no small-fingerprint estimate.

No claim that these four parents satisfy Residual11 or survive a future pruned rank. No claim that the Sidon container method itself is false: a different fingerprint, an admissibility restriction, or a genuine conflict hypergraph may resolve the collisions.

## Next exact target (proposed, not proved)

For a finite cutoff N, fix the actual rank V, a finite live-parent domain L_N and a conflict relation derived from certified paid comparisons. For every admissible subset I of L_N, construct a deterministic encoding F(I) and decoder C with I subset C(F(I)); if exact reconstruction is needed, prove it explicitly, otherwise state the container inclusion only. Prove a uniform bound on the number of possible fingerprints and a nontrivial bound on container size or its residual conflict structure. In a counting argument use I mapped injectively to (F(I), I subset C(F(I))), not necessarily F alone. Prove that the resulting bound actually forces a valid action on every remaining parent before invoking all-child induction. The row-plus-gap collision kills only the naive injective pair code; it does not kill a container inclusion proof. Do not assume live parents are Sidon sets or independent sets of an unspecified graph.

## Verification boundary

Executed independent exact integer tests for the two rows, including the four named witnesses. Collatz/LiveParentFingerprint.lean contains four candidate declarations, using the local Engine shortcut map and an explicit binary-length Boolean test. The upstream row membership and exact adapter to the pinned sparse predicate are not formalized in this module. Local Lean/lake unavailable, so no kernel receipt or axiom certification is claimed. Dedicated warning-free CI checks the module, exact finite replay, and named axiom reports. No upstream submission, no universal Collatz result.
