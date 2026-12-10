# Collatz — the exploded engine

The Collatz conjecture as an exploded engine: the shortcut map, the
climb/halving structure, coalescence, chain compression, and the remaining
frontier — Lean-certified, component by component.

**Status: partially certified; the full Collatz conjecture remains OPEN.**
Definitions and statement pins are in `Collatz/Engine.lean`. The independently
checked `Collatz/Certified.lean` proves the exact G-chain pin, the local odd
meeting identity, and a strict inequality ruling out the naive even-exit
version of that meeting. The open second-meeting identity, cycle exclusion,
and divergent-orbit exclusion remain unresolved. See [ENGINE.md](ENGINE.md).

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

## First verified partial results

- `Collatz.gChainStatement_proved`: for every rational `x` and `ℓ`,
  `G^[ℓ](x)+5=(9/8)^ℓ·(x+5)`. Discharges the **exact** existing G-chain pin.
- `Collatz.odd_shortcut_bridge`: for every odd `m`,
  `T³(4m+1)=T(m)`.
- `Collatz.even_exit_naive_bridge_obstruction`: for every odd `m`,
  `T(m)<T³(2m+1)`; thus substituting `2m+1` into the previous
  three-step bridge cannot close the even-exit gap. This says nothing about
  later meetings or other formulas.
- Reproduction: `python3 scripts/svenbot_gap_probe.py --self-test` checks
  825 coalescence, 258 odd-bridge, and 492 even-exit finite cases,
  including the obstruction `n=27` (`107≠23`). These finite checks
  are exploratory corroboration, not universal theorems.
- Optional local Svenbot conjecture generation: run
  `python3 scripts/svenbot_gap_probe.py --svenbot-model YOUR_INSTALLED_OLLAMA_MODEL`
  with a locally installed Svenbot and Ollama model. Any suggested lemma is
  untrusted until independently formalized and verified. **No model is
  installed or downloaded by the probe.**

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
