# Collatz: partial results in Lean 4

Start with a positive integer. Halve it if it is even; triple it and add one if it is odd. The [Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture) says that repeating this always reaches 1.

**The conjecture is open, and nothing here proves it.** This repository breaks the problem into parts, proves some of them in Lean and records exactly where the argument stops.

## Three results to start with

Here `T` is the shortcut map: `T(n) = n/2` for even `n` and `(3n+1)/2` for odd `n`. All three proofs are in [`Collatz/Certified.lean`](Collatz/Certified.lean).

| Result | Lean declaration |
| --- | --- |
| For every odd `m`, three steps from `4m+1` land exactly where one step from `m` does | `odd_shortcut_bridge` |
| For every odd `m`, three steps from `2m+1` land strictly above one step from `m`, so the same shortcut fails there | `even_exit_naive_bridge_obstruction` |
| A closed form for iterating the one-halving map: `G^[k](x) + 5 = (9/8)^k · (x + 5)` | `gChainStatement_proved` |

**What is missing:** a proof that the repeated reduction always reaches a smaller starting number, which would rule out both nontrivial cycles and unbounded orbits. [ENGINE.md](ENGINE.md) tracks the status of each part.

## Check it yourself

With [Lean installed](https://lean-lang.org/install/):

```bash
git clone https://github.com/Svyable/collatz
cd collatz
lake exe cache get
lake build
```

The latest [verification run on `main`](https://github.com/Svyable/collatz/actions/runs/49445368609) passed. For a quick finite check that needs only Python, run `python3 scripts/svenbot_gap_probe.py --self-test`. It tests 1,575 cases and is not a proof.

The rest of this page is for readers who want the details.

## The engine in one paragraph

Write the shortcut map `T(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`.
Every odd start decomposes as `n = 2^r·u − 1` (`u` odd, `r ≥ 1`): an opening
climb of length `r`, then `g = v₂(3^r·u − 1)` halvings. The PP-0008
coalescence identity collapses every `g ≥ 2` block — the trajectory of `n`
meets the trajectory of the strictly smaller `m = (n−1)/2` — so a *least*
nonterminating origin has `g = 1`. The one-halving chains then collapse by
valuation into exact closed forms, and the odd-valuation exits bridge to
smaller origins. What remains is one exit shape: `h` even, `y_k = 2m+1`,
`g(y_k) = 1` — now treated by a conditional meeting/recursion identity.
The frontier is whether the *iterated* meeting mechanism reaches a smaller
origin for every relevant positive input; currently it is not proved.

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

## Cell 1 port — conditional M2/R2 (not a Collatz proof)

- `Collatz.Scaleup.P1.second_meeting_engine`: under the stated odd-valuation
  and exact-factor witness assumptions, the engine's iterates meet `T(m')`.
- `Collatz.Scaleup.P1.recursion_step_engine`: the even-valuation case returns
  a new exit `2m'+1`, with no claim that the origin decreases.
- `Collatz.Scaleup.P1.step_eq_engine` and `iter_eq_engine`: the
  independently sourced statements agree with our exact `collatzStep` and
  finite iterations.
- Reproduction: `python3 scripts/p1_explore_exit.py` and
  `python3 scripts/p1_iterate_stats.py`, taken from
  [unsolved-math-lab PR #39](https://github.com/Svyable/unsolved-math-lab/pull/39)
  at `7ed84a48` and run in CI. The 9,123 reported successful
  finite F-iteration tests do **not** imply uniform termination.
- Lean source originally proved under 4.36.0, adapted for this repository's
  pinned 4.35.0-rc2 toolchain. No universal conjecture assumed.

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
