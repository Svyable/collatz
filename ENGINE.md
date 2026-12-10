# ENGINE.md — Collatz, exploded

The conjecture decomposed into its engine components, with dependency arrows
and certification status per component. Status is per component, not per
repo: a component is **certified** only when its Lean proof has exit 0, zero
sorry, standard axioms only, and a certification trace on a PR. Everything
else is marked exactly as it stands.

**Current repo status: certified partial identities, conjecture open.**
The core definitions and pins are in `Collatz/Engine.lean`. Independent
formal proofs are in `Collatz/Certified.lean` and `Collatz/Scaleup/P1.lean`.
The conditional second meeting (M2) and recursion step (R2) are proved, but
no theorem shows that repeated recursion reaches an origin smaller than the
start. Full cycle and divergence exclusions also remain unproved.

## Dependency graph

```
Core engine (T, climb, g)
      │
      ▼
Coalescence (g ≥ 2 identity · g = 1 chain collapse · G-chain)
      │
      ▼
Bridge (odd-h meeting · even-h bridge)
      │
      ▼
Minimality (least origin has g = 1 · low-orbit envelope · n ≡ 123 mod 256 out)
      │
      ▼
The gap (uniform F-termination · cycle-side closure · full Collatz)
```

The boundary (Principia's reported reduction) sits OUTSIDE this graph: it is
blocked at Phase 1 and contributes no arrows. See §6.

## 1. Core engine

| Piece | Statement | Status |
|---|---|---|
| Shortcut map | `T(n) = n/2` if `n` even, `(3n+1)/2` if `n` odd | [DEF] in `Collatz/Engine.lean` |
| Climb decomposition | odd `n = 2^r·u − 1`, `u` odd, `r ≥ 1` | [DEF] `Climb` in `Collatz/Engine.lean`; uniqueness lemma pending |
| Halving count | `g = v₂(3^r·u − 1)` | [DEF] `halvingCount` in `Collatz/Engine.lean` |
| Nontermination | orbit never reaches 1 (covers divergence AND cycles in one notion) | [DEF] `nonterminating` in `Collatz/Engine.lean` |
| The target | `collatzConjecture`: every positive `n` reaches 1 | [PIN] in `Collatz/Engine.lean`; same statement as fc's `collatz_conjecture` |

## 2. Coalescence

Source: PP-0008, `Svyable/postprint` PR #12
(`research/collatz-g2-frontier-20261209`).

| Piece | Statement | Source | Status |
|---|---|---|---|
| Arbitrary-climb identity | `g ≥ 2`, `m = (n−1)/2`: `T^{r+2}(n) = T^{r+1}(m) = (3^r·u − 1)/4` | `6cce04ff` | Written + replayed (65,536 checks). **Lean certification in progress** |
| Chain collapse | `g = 1`, `r ≥ 2`, `h = v₂(3^{r−1}u − 1)`, `3^{r−1}u − 1 = 2^h·w`: `T^{r+1+2j}(n) = 1 + 3^{j+1}·2^{h−1−2j}·w` | `723090fa` | Written + replayed (24,003 checks). **Lean certification in progress** |
| G-chain compression | `G(x) = (9x+5)/8`, `G^ℓ(x)+5 = (9/8)^ℓ·(x+5)` | `723090fa` (proposed) | **CERTIFIED**: exact `gChainStatement` in `Collatz/Certified.lean`; the purported maximal-chain-length formula is a separate, unproved claim |

Net effect: the entire `g ≥ 2` class is eliminated as a possible *least*
nonterminating origin, without requiring forward descent; the `g = 1` chains
compress by valuation instead of by following iterates. Two-halving
enumeration is dead — there is nothing left to enumerate there.

## 3. Bridge

| Piece | Statement | Source | Status |
|---|---|---|---|
| Odd-h meeting | `h` odd, `m = 3^{k+1}·w`, `k = ⌊(h−2)/2⌋`: `T^{r+2k+4}(n) = T(m)`, via `T³(4m+1) = T(m)` for odd `m` | `723090fa` | Written + replayed (11,907 checks). **Lean certification in progress** |
| Even-h bridge | prior coalescence supplies the bridge whenever the exit has ≥ 2 halvings | `723090fa` | Written + replayed (5,973 checks). **Lean certification in progress** |
| **CERTIFIED conditional second meeting and recursion** | `h` even, `y_k = 2m+1`, `g(y_k) = 1`: M2 meets `T(m')` when the twin valuation is odd, R2 reaches another exit when it is even. The exact witness and parity premises are explicit in Lean. | unsolved-math-lab PR #39; `Collatz/Scaleup/P1.lean` | **CERTIFIED conditional identities.** `m'` need not be less than the original `n` (e.g., `n=103` gives `m'=111`). **OPEN:** uniform termination of iterated bridge `F`. |

The strategic advance is from individual residue elimination toward exact
chain compression and symbolic exit coalescence. The remaining objective is
to close the even-valuation exit, not to enumerate more already-covered
profiles.

### Certified local meeting/no-go lemmas

- `Collatz.odd_shortcut_bridge` proves
  `T³(4m+1)=T(m)` **for every odd `m`**, without assuming
  convergence. This is the local bridge identity only, NOT the
  full `oddMeetingStatement` pin involving `r,u,h,k`.
- `Collatz.even_exit_naive_bridge_obstruction` proves
  `T(m)<T³(2m+1)` **for every odd `m`**. The tempting substitution
  `4m+1 → 2m+1` is therefore impossible for this *particular*
  three-step target, though a later meeting could still exist.
- All three proved theorems have a successful Lean 4.35.0-rc2
  build and `#print axioms` audit showing only `propext`,
  `Classical.choice`, and `Quot.sound` as applicable.
  The source line of truth is the current CI run attached to the PR.
- `scripts/svenbot_gap_probe.py` provides bounded arithmetic
  falsification/regression and an **opt-in** local Svenbot proposal
  stage. A model suggestion is never a proof or certificate.

## 4. Minimality

| Piece | Statement | Source | Status |
|---|---|---|---|
| Least origin has `g = 1` | a least nonterminating origin has exactly one halving after its initial climb | `6cce04ff` | Written (follows from coalescence). **Lean certification in progress** |
| Low-orbit envelope | if `n` is the least nonterminating origin, every odd orbit point `x` with `n ≤ x < 2n+1` has exactly one halving after its climb | `6cce04ff` | Written. **Lean certification in progress** |
| Residue elimination | the entire class `n ≡ 123 (mod 256)` is eliminated as a possible least nonterminating origin | `723090fa` | Written. **Lean certification in progress** |

Note the reduction uses *nontermination*, not divergence alone — so it
preserves both the cycle and the escape obligations.

## 5. The gap

What remains, in order:

1. **Uniform F-iteration termination** — the even-exit M2/R2 identities are
   certified, but no globally decreasing measure or bound proves that the
   iteration reaches an origin smaller than its start (§3). This is the
   highest-value mathematical target.
2. **Cycle-side closure** — the coalescence/minimality argument applied to
   cycles: constrain the least element of a nontrivial cycle. The
   Collatz-gap matrix is attacking this cell now.
3. **Full Collatz** — both obligations: `noDivergentOrbit` and
   `noNontrivialCycle`. In this engine's vocabulary both are the single
   statement `collatzConjecture` (§1).

The frontier's character: the next breakthrough is a *uniform* result — no
exceptional cases, no non-uniform constants, no bounded search standing in
for a theorem. Incremental shrinking (finer grids, better constants,
case-by-case enumeration) is dead as a strategy here, as it was for the
two-halving frontier. M2/R2 alone are not a uniform bridge: their iterated smaller-origin
termination remains open.

## 6. Boundary — do not import claims

**Principia's reported reduction is BLOCKED at Phase 1 and contributes
nothing to this engine.** The record:
[`Svyable/unsolved-math-lab` PR #32](https://github.com/Svyable/unsolved-math-lab/pull/32)
(`research/collatz/COLLATZ-214-PIN.md`).

- No qualifying public Lean theorem was located whose conclusion is
  unrestricted Collatz and whose only unresolved premise is the exact
  `(2;1,4)` statement. (Located, not "exists nowhere" — that distinction
  is preserved.)
- All four gates unverified: provenance (no public repo / pinned SHA),
  specification (the `(2;1,4)` progression is unknown publicly),
  certification (no build, no `#print axioms`), leverage (provisional case
  compression at best).
- The reported remainder is a list, not a profile: one g8 progression plus
  a g≤7 callback of ~5 profiles — and the cycle side is not in the
  reduction at all. Advertised `P ⟹ C`; reported `(P ∧ R) ⟹ D`
  (uncertified); `C` still needs `D ∧ Y ⟹ C`. Solving `(2;1,4)` alone
  would not establish Collatz under the reported dependency structure.

**Reactivation criterion:** publication of a reproducible formal artifact
exposing the complete premise list and dependency closure. Until then,
PP-0008 stays an independent track and this repo ports only its own
certified results.

## Porting queue

Rule: port certified material into this repo as PRs as the certification
lands. Each port is labeled with its source commit and certification trace
(build run + axiom audit). Nothing ports without a trace. The published
PP-0008 release is never touched.

| Port | Source | Status |
|---|---|---|
| Core engine defs + statement pins | this scaffold | ✅ Landed (scaffold commit) |
| G-chain identity, local odd bridge and even-exit naive no-go | `Collatz/Certified.lean` | ✅ Lean-certified partial theorems; exact G-chain pin discharged |
| Conditional M2/R2, engine adapters and source replay | unsolved-math-lab PR #39 | ✅ Ported with standard-axiom and replay CI; uniform F termination OPEN |
| Arbitrary-climb coalescence identity | `6cce04ff` | ⏳ Awaiting certification trace |
| Chain-collapse identity | `723090fa` | ⏳ Awaiting certification trace |
| G-chain compression | `723090fa` | ⏳ Awaiting certification trace |
| Odd-h meeting identity | `723090fa` | ⏳ Awaiting certification trace |
| Even-h bridge | `723090fa` | ⏳ Awaiting certification trace |
| Minimality (`g = 1`) + envelope + `n ≡ 123 mod 256` | `6cce04ff` / `723090fa` | ⏳ Awaiting certification trace |
| Conditional M2/R2 even-exit identity and canonical adapters | unsolved-math-lab PR #39 → `Collatz/Scaleup/P1.lean` | ✅ Lean-certified partial identities; first witness need not be smaller |
| Uniform termination of iterated F and smaller-origin closure | — | 🔲 OPEN: no global termination argument, no proof of Collatz |
| Cycle-side closure | Collatz-gap matrix | 🔲 Attack in progress elsewhere |
| Full Collatz | — | 🔲 The gap |
