# Substitution parity itineraries — audit + formal core

**Claim audited** (Sven scout pass, Dec 11 2026; written generalization,
not Lean-checked there, no novelty claim): if a binary substitution
replaces both digits by distinct blocks of the same length `L` and the
same ones-count `r`, then a non-eventually-periodic fixed word cannot be
a Terras parity itinerary, even after dropping a finite prefix. The
scout's move: multiply the generating series by `(1-z)`, cutting
denominator growth so a quadratic auxiliary polynomial suffices; 7,055
exact checks reported on length-three two-odd-step cases. Starting
point: Sharpe's one-word Rung1 (`msharpe248/collatz`,
`lean/Collatz/Rung1.lean`, σ : 1 ↦ 110, 0 ↦ 011).

**Verdict: claim stands as written mathematics (Mahler method), with two
audit corrections below. Finite core is Lean-certified here (PURE);
the Mahler step is written only. Missing link unchanged: no residual
Collatz family is known to have this substitution structure, so this
excludes a word class, not a survivor family.**

## Exact mechanism

Let `w` satisfy the block equation `w[Lq+j] = block_{w[q]}[j]`,
`F(z) = Σ w_i z^i`, `A, B` the block polynomials. Then

```
F(z) = A(z)/(1-z^L) + (B-A)(z)·F(z^L),     α := 2^L/3^r.
```

Equal ones-count gives `(1-z) ∣ (B-A)` — Sven's `(1-z)` factor is
already inside the functional equation. Prefixes of length `L·M` have
exactly `r·M` ones and correction term

```
D_{L·M} = d_A·geomS(2^L,3^r,M) + (d_B - d_A)·preS(w, 2^L, 3^r, M)
```

(`block_prefix_formula`, Lean). The coefficient is nonzero:
**`d` is injective on blocks of fixed length and ones-count**
(`dFun_injective`, Lean) — parity of `d(x·xs) = x·3^(ones xs) + 2·d(xs)`
reads off the first letter, then recurse. Distinct + equal-ones is
exactly what makes `d_B - d_A ≠ 0`; no extra hypothesis needed.

If the itinerary of `n` is the `s`-shift of `w`, the exact orbit formula
gives the link divisibility (`itinerary_link`, Lean, every shift `s`):

```
2^(L·M) ∣ 3^(wordJ w s)·(d_A·geomS + (d_B-d_A)·preS) + 3^(r·M)·(2^s·n - wordD w s)
```

the finite shadow of "`F(α)` is rational in ℚ₂" (divide by `3^(rM)`,
let `M = L^k → ∞` 2-adically; `v₂(α) = L`).

## Mahler step (written, not Lean)

Padé auxiliary `E(z) = p₀(z) + p₁(z)F(z)`, `deg pᵢ ≤ D`,
`ord_z E ≥ N = 2D+1` (counting). `E ≢ 0`: otherwise `F` is rational,
hence `w` eventually periodic — excluded. Iterate the functional
equation to express `E(α^(L^k))` through `F(α)`:

- **Valuation:** `v₂(E(α^(L^k))) = N·L^(k+1) + O(1)` (leading term
  dominates 2-adically for large `k`, so `E(α^(L^k)) ≠ 0` eventually).
  Clearing the transformation denominators `(B-A)(α^(L^j))`,
  `(1-α^(L^(j+1)))` only *adds* valuation.
- **Height:** transformed coefficient degree `≤ L^k(D+3)`
  (recurrence `deg ↦ L·deg + 2L - 1`), coefficient log-height `O(k)`
  (product of `k` fixed-shape matrices), so the cleared integer has
  `log₂|·| ≤ r·L^k(D+3)·log₂3 + O(k)` if `F(α)` is rational.
- **Margin:** need `2·D·L > r(D+3)·log₂3`. Since `r ≤ L-1`,
  `r·log₂3 < 1.585·L < 2L`: holds for large `D` (replay: `D ≤ 11`
  suffices for all `L ≤ 60`, worst case `r = L-1`).
  `mahler_contradiction` (Lean) is the abstract final step.

**Audit correction 1 — quadratic is sufficient but not necessary.**
A *linear* auxiliary at large degree `D` already has the margin above,
and its zero-estimate is elementary (`E ≡ 0 ⇒ F` rational ⇒ eventually
periodic). A quadratic auxiliary `p₀ + p₁F + p₂F²` has a harder
zero-estimate: `E ≡ 0` says `F` is algebraic of degree ≤ 2, and
excluding that for a non-eventually-periodic automatic word needs a
real theorem (Fatou / Pólya–Carlson / Mahler zero estimate), not
counting. The `(1-z)` trick buys margin at small degree; it does not
remove that obligation. Recommend the linear large-`D` route for any
formalization.

**Audit correction 2 — prolongability.** A fixed word need not exist:
if `a₀ = 1` and `b₀ = 0` neither seed is prolongable (286 of 1,148
ordered pairs with `L ≤ 6` in the replay). Those cases are vacuous for
`σ` but not for `σ²`, whose blocks `σ(a), σ(b)` have length `L²`,
ones-count `rL`, and are distinct; the same argument excludes
`σ²`-fixed words. The Lean core takes the block equation as hypothesis,
so it applies to either.

Edge cases are forced: distinct equal-ones blocks require
`1 ≤ r ≤ L-1`, `L ≥ 2`. No density restriction: the argument works on
both sides of the corridor `r/L ⋚ log2/log3` (Sharpe's `2/3` is the
hard side, `8 < 9`). Non-eventual-periodicity is used only in the
zero-estimate; whether distinctness alone forces it is not resolved
here and not needed.

## Labels

- **PURE (Lean, this PR):** `dFun_injective`, `block_prefix_formula`,
  `itinerary_link`, `mahler_contradiction` — see axiom audit in
  `verify.sh` output.
- **Computational:** `replay.py`, 36,091 exact checks (injectivity
  `L ≤ 9`; prefix formula + functional equation for prolongable pairs
  `L ≤ 6`; exponent margin `L ≤ 60`). Sven's 7,055-check count is
  reported, not reproduced; this replay is independent.
- **Written only:** Padé existence, Mahler height/valuation estimates,
  rational ⇒ eventually periodic.
- **Open / missing link:** showing any actual residual family
  (StepOn survivors, Principia low clocks) has substitution-itinerary
  structure. Until then this is a word-complexity rung, not a
  discharge. Novelty not claimed; Sharpe Rung1 is the one-word case
  (`L=3, r=2, d_A=5, d_B=10`, margin `3^14 < 2^24` at `D=4`).

## Files

- `SubstitutionCore.lean` — formal core (Mathlib tactics, axiom audit).
- `replay.py` — exact replay above.
- `verify.sh` — Lean build + replay + no-sorry gate.
