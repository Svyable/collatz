# Collatz — the exploded engine

The Collatz conjecture as an exploded engine: the shortcut map, the
climb/halving structure, coalescence, chain compression, and the remaining
frontier — Lean-certified, component by component.

**Status: scaffold.** The engine is decomposed and its statements are pinned
in `Collatz/Engine.lean`. Nothing in this repo is claimed proved yet: the
proofs live on the PP-0008 research branch and port here as PRs as their Lean
certification lands, each labeled with its source commit and certification
trace. See [ENGINE.md](ENGINE.md) for the map and the porting queue.

## The engine in one paragraph

Write the shortcut map `T(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`.
Every odd start decomposes as `n = 2^r·u − 1` (`u` odd, `r ≥ 1`): an opening
climb of length `r`, then `g = v₂(3^r·u − 1)` halvings. The PP-0008
coalescence identity collapses every `g ≥ 2` block — the trajectory of `n`
meets the trajectory of the strictly smaller `m = (n−1)/2` — so a *least*
nonterminating origin has `g = 1`. The one-halving chains then collapse by
valuation into exact closed forms, and the odd-valuation exits bridge to
smaller origins. What remains is one exit shape: `h` even, `y_k = 2m+1`,
`g(y_k) = 1` — the second meeting identity. That is the frontier.

## Sources

- **PP-0008 research branch** (the proofs): [`Svyable/postprint`](https://github.com/Svyable/postprint),
  PR #12, branch `research/collatz-g2-frontier-20261209` — commits `6cce04ff`
  (arbitrary-climb coalescence) and `723090fa` (one-halving collapse and
  bridge). A separate coordinator is Lean-certifying that material now.
  The published PP-0008 release is untouched by this repo.
- **Principia reduction — blocked, not imported:**
  [`Svyable/unsolved-math-lab` PR #32](https://github.com/Svyable/unsolved-math-lab/pull/32)
  (`research/collatz/COLLATZ-214-PIN.md`) records the adversarial Phase 1
  verdict: no qualifying public Lean theorem was located for the reported
  reduction; all four gates unverified. Nothing from that reduction is used
  here. Reactivation requires a reproducible formal artifact exposing the
  complete premise list and dependency closure.
- **Formal-conjectures statement:** `FormalConjectures/Wikipedia/CollatzConjecture.lean`
  already states the conjecture (`collatz_conjecture`, standard iteration).
  This repo's `collatzConjecture` is the same statement in the engine's own
  vocabulary, not a duplicate claim.

## Rules

- PRs only, no issues. Nothing lands as solved until fully certified
  (Lean exit 0, zero sorry, standard axioms only, exact statement match).
- A certified reduction or falsification is a legitimate deliverable if
  explicitly labeled as such — never as a solved conjecture.
- No upstream formal-conjectures PRs without Sven's per-PR approval.
- PP-0008 stays an independent track; this repo ports its certified results,
  it does not merge tracks.
