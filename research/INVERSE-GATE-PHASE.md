# Inverse dyadic phase gate generator

Status: fourteen public core theorems compiled locally on Lean 4.35.0
with the standard axiom audit. Three engine adapter theorems await the
repository-pinned Lean 4.35.0-rc2 / Mathlib CI. No universal solution,
strict residual shrink, or novelty relative to the upstream ledger is claimed.

## Arithmetic bridge

For a profile gate c=10+144k, its two endpoints after four shortcut
steps are x=2+27k and y=152+2187k=81x-10. Thus any vertex n not
divisible by 3 admits a gate seed: choose d in 0..17 such that
2^d n is 2 mod 27, then k=(2^d n-2)/27. The power-of-two lift
returns to n in d steps. The bound 17 is sharp (n=4), and the
phase repeats every eighteen doublings. Multiples of three have
no such pure dyadic phase.

The exact original-wallet price test is
3c+2=16*2^d*n, so c<B iff 16*2^d*n<3B+2.
For a sparse original parent, this is sufficient for strict rank
affordability only if the gate is itself sparse. More generally
use the explicit admitted and rank predicates in the engine adapter.
This construction never infers sparse membership.

If the gate is paid, any shortcut-invariant predicate has
P(n) iff P(81*2^d*n-10). A one-gate profile certificate is obtained
by taking n on the lower target orbit and matching this destination
with the upper target orbit. The engine adapter proves the original
comparison under the original wallet (not a new intermediate wallet).
This gives an explicit inverse arithmetic generator for the quotient
graph, not a guarantee of an inter-component edge or a terminating search.

## Exact bounded replay

Input: TriplingMersenneSupport.lean at
https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/TriplingMersenneSupport.lean
The existing decoder checks the published TSV SHA-256.

`python3 scripts/inverse_gate_phase.py /path/to/TriplingMersenneSupport.lean`

For 0 <= j < 20000, the parent B=3178+4608j had 334 sparse
instances. 333 had no direct meeting of their two endpoint orbits
within their binary-length horizon. The phase generator located
232 distinct (parent, paid gate) seeds across 170 of these parents;
168 were alternatives to the known smaller parent 298+432j,
across 129 parents. Eight one-gate paths met within the native
horizon per segment; all eight used the known smaller parent.
No alternative one-gate success was found. After excluding those
eight parents, 33 distinct sequential two-gate paths (per seed
and second gate) and 15 opposed pairs were checked; neither yielded
a meeting. No reverse one-gate hit occurred. This is a scoped
negative search, not a nonexistence theorem. Residual11 was not
tested here. The scan uses only the least of the first 18 phases;
it does not exhaust all dyadic lifts, inverse words, or orientations.

Next attack: do not expand the clock. Use the explicit phase
transport to derive a symbolic relation between destination
coordinates, then test for a rank-affordable gate chain with
mixed inverse words. A failed bounded search does not rule out
an unbounded certificate.
