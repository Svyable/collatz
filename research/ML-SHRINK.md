# Front C — ML-SHRINK at τ = (−1 ∈ ℤ₂, 1 ∈ ℤ₃): PROVED

Date: 2026-12-10. Status: **written proof of ML-SHRINK** (Theorem 1:
every orbit-only template valid at τ, starting from `x = t`, has slope
`α ≥ 1`; hence `α*(τ) = 1`), plus the exact reduced-word dichotomy
scope for general profinite `τ` (§5) and the finite-atlas consequence
(§4: no orbit-only shrink factor `< 1` on any neighbourhood of τ, and
first-gate slope `≥ 1/9` near τ). Computational verification of the
proof structure on capped BFS states: `verify_mlshrink.py`, exit 0
(finite checks only; the proof does not depend on them). No merges.

## 0. Definitions used (LOWCOST.md, exactly) and definition gaps flagged

From `paid-gate-adapter/attack/front2-lowcost/LOWCOST.md` setup and §6,
and its script `verify_lowcost.py` (the only place "valid at τ" is made
operational):

- Node `x = αt + β`, `α = 2^A3^B > 0`. Orbit-only moves:
  `D: x ↦ 2x` (always valid), `H: x ↦ x/2` (`x` even),
  `O: x ↦ (3x+1)/2` (`x` odd), `P: x ↦ (2x−1)/3` (`x ≡ 2 (mod 3)`).
  Gate moves `G: x ↦ 9x−1` (gate `c = x`), `g: x ↦ (x+1)/9`
  (gate `c = (x_before+1)/9`, `x_before ≡ 8 (mod 81)`) are **not**
  orbit-only.
- A template is a fixed move sequence; its validity set is a residue
  class modulo some `M = 2^p3^q`, intersected with `t ≡ 1 (mod 3)` and
  positivity. Slope `α` is the coefficient of `t` at the end.
- `α*(τ) = inf{α : orbit-only template valid at τ, starting from
  x = t, ending at slope α, with β ≥ −B₀ for some fixed B₀}`,
  `τ = (−1 ∈ ℤ₂, 1 ∈ ℤ₃)`. "Valid at τ" in the script: track
  `ξ₂ = −α + β`, `ξ₃ = α + β` (the images of `τ₂ = −1`, `τ₃ = 1`
  under the affine template); `H/O` validity is read from `ξ₂ mod 2`
  in `ℤ₂`, `P` validity from `ξ₃ mod 3` in `ℤ₃`, `D` always valid.

**Definition gaps flagged.** (i) LOWCOST.md does not define "orbit-only"
or "valid at τ" in prose; both are taken from `verify_lowcost.py`
(`DHOP` moves, `ξ₂/ξ₃` validity) as above. (ii) The tameness condition
`β ≥ −B₀` in `α*(τ)` is **not needed**: Theorem 1 holds for every
orbit-only word valid at τ, with no condition on `β`. (iii) "Valid at
τ" vs "valid on a neighbourhood of τ": each move condition is a
congruence condition on an intermediate affine form, so validity at τ
implies validity on a clopen neighbourhood
`t ≡ −1 (mod 2^p), t ≡ 1 (mod 3^q)` for some `p, q` depending on the
word (and conversely a template valid on a neighbourhood of τ is valid
at τ). We prove the statement for validity at τ; §4 uses the
neighbourhood form. (iv) Starting point is `x = t` as in LOWCOST §6,
not `e₁ = 4096t`; the result is about shrink relative to `t`.

Write `r = −ξ₂`, `s = ξ₃`, so initially `(r, s) = (1, 1)` and
`α = (r + s)/2` (both sides multiply by `2, 1/2, 3/2, 2/3` under
`D, H, O, P` respectively; check `O: r' = (3r−1)/2, s' = (3s+1)/2`,
`P: r' = (2r+1)/3, s' = (2s−1)/3`, `D/H: r, s` double/halve).
`H` valid iff `r` even in `ℤ₂`, `O` valid iff `r` odd in `ℤ₂`,
`P` valid iff `s ≡ 2 (mod 3)` in `ℤ₃`. Throughout, `r ∈ ℤ₂` and
`s ∈ ℤ₃` are preserved (initially integers; `D` trivial, `H/O` divide
`r` by 2 exactly when parity allows and divide `s` by 2, a unit in
`ℤ₃`; `P` divides `r` by 3, a unit in `ℤ₂`, and `2s−1` by 3 exactly
when `s ≡ 2 (mod 3)`).

**Theorem 1 (ML-SHRINK, written proof).** Every orbit-only word valid
at `τ = (−1, 1)`, starting from `x = t`, ends with `r ≥ 1`, `s ≥ 1`,
hence slope `α = (r+s)/2 ≥ 1`. Therefore `α*(τ) = 1` (empty word
attains `α = 1`), with no excursion cap and no tameness hypothesis.
In particular the capped BFS evidence of LOWCOST §6 (`min α = 1`,
excursion `α ≤ 4096`, 12,389 states) is now a theorem: paths
excursioning above any cap and returning below `α = 1` do not exist.

## 1. Reduction: inverse pairs cancel

`D/H` and `O/P` are inverse affine maps:
`H(D(x)) = D(H(x)) = x`, `P(O(x)) = O(P(x)) = x`.
Deleting an adjacent inverse pair `DH, HD, OP, PO` from a valid word
leaves a valid word with the same final state (the state after the
pair equals the state before it, so validity of all remaining moves is
unchanged). Iterating, every valid word has a **reduced** form with no
adjacent inverse pair, same final `(r, s, α)`. It suffices to prove
Theorem 1 for reduced words.

Group a reduced word into maximal blocks. A block of scaling-about-0
moves is `D^c` (`c ≥ 1`) or `H^k` (`k ≥ 1`) — not both, since `DH/HD`
at a block boundary is a forbidden inverse pair — and a block of
scaling-about-(−1) moves is `O^b` or `P^k`. Block types alternate.

## 2. Block structure at τ: H never occurs, O only first

Three transition obstructions, all from validity at the block boundary:

1. **No `O` block after a `D` block.** After `D^c`, `c ≥ 1`,
   `r` is even in `ℤ₂` (it is `2^c` times an element of `ℤ₂`);
   `O` requires `r` odd.
2. **No `H` block after a `P` block.** `P` sends `p := r − 1` to
   `2p/3`; after `P^k`, `k ≥ 1`, `p = (2/3)^k p_before` with
   `p_before ∈ ℤ₂`, so `v₂(p) ≥ k ≥ 1` or `p = 0`. `H` requires
   `r` even, i.e. `p` odd, `v₂(p) = 0`. Impossible.
3. **Initial block is `D` or `O`** (`r = 1` odd kills `H`;
   `s = 1 ≢ 2 (mod 3)` kills `P`). If initial block is `O^b`, then
   `r = 1` throughout it (`O` fixes `r = 1`: `(3·1−1)/2 = 1`), so a
   following `H` block is impossible (`r` odd); next block is `D`
   or the word ends.

Hence a reduced valid word at τ has the exact form

```
O^b  (D^{c₁} P^{k₁} D^{c₂} P^{k₂} ⋯)      b ≥ 0, cᵢ ≥ 1, kᵢ ≥ 1,
```

possibly ending in a `D` block, possibly empty. **`H` never occurs;
`O` occurs only in the initial block.** The only shrinking moves in a
reduced word are the `P` blocks, each preceded by a `D` block. This is
the separating structure the capped BFS was seeing: the invariant
`ξ₂ ≤ −1, ξ₃ ≥ 1` of LOWCOST §6 is `r ≥ 1, s ≥ 1`, and its missing
preservation step under `H` is vacuous after reduction — `H` is
absorbed into inverse-pair cancellation, and `P` preservation is
Lemma 3 below.

## 3. Invariants in the D/P phase and the P-block lemma

For a reduced word, let `C` = total number of `D` moves so far,
`B = b −` (total number of `P` moves so far), `L = C + B`. Then
`α = 2^C (3/2)^B` (initial `O^b`: `α = (3/2)^b`; `D` doubles `α`,
`P` multiplies by `2/3`). We maintain, at every prefix of the reduced
word:

- **(I1)** `r ≥ 1`, `s ≥ 1`.
- **(I2)** `s + 1 ≥ 2 (3/2)^L`.
- **(I3)** `s + 1 = m / 2^a` for an integer `m > 0`, where
  `a = max(B − C, 0)` (denominator of `s+1` divides `2^a`).

Base (empty word): `r = s = 1`, `C = B = L = 0`, `s+1 = 2`, `a = 0`.
Initial `O^b`: `r = 1`, `s + 1 = 2(3/2)^b` (since `O` sends
`s+1 ↦ (3/2)(s+1)`), `L = b`, `a = b`, `m = 2·3^b`. (I1)–(I3) hold,
with equality in (I2).

**D move** (`C ↦ C+1`, `L ↦ L+1`, `B` fixed): `r, s` double, (I1)
preserved. (I2): new `s+1 = 2s+1`. If `L ≥ 0`, by (I2) before,
`2s+1 = 2(s+1) − 1 ≥ 4(3/2)^L − 1 ≥ 3(3/2)^L = 2(3/2)^{L+1}`,
using `(3/2)^L ≥ 1`. If `L < 0`, `2s+1 ≥ 3` by (I1) and
`2(3/2)^{L+1} = 3(3/2)^L < 3`. (I3): `s+1 = m/2^a` gives new
`s+1 = (2m − 2^a)/2^a`; numerator is even, so the denominator divides
`2^{a−1}` if `a ≥ 1` (and `a` drops by exactly 1 when `B > C`, since
`a' = max(B−C−1, 0)`), and is an integer if `a = 0` (then `a' = 0`).

**P move, (I2)/(I3)** (`B ↦ B−1`, `L ↦ L−1`, `C` fixed):
`s+1 ↦ (2/3)(s+1)`, so (I2) scales exactly. For (I3): validity of
`P` is `s ≡ 2 (mod 3)`, i.e. `v₃(s+1) ≥ 1` (as `s ∈ ℤ₃`). With
`s+1 = m/2^a`, `v₃(s+1) = v₃(m)`, so `3 | m`; new
`s+1 = 2m/(3·2^a) = 2(m/3)/2^a`, and the factor 2 in the numerator
cancels one power of 2 in the denominator when `a ≥ 1`, matching
`a' = max(B−1−C, 0)`. If `a = 0`, new `s+1` is an integer and
`a' = 0`.

**Lemma 3 (P block preserves (I1)).** Let a `P` block of length
`k ≥ 1` start from a state satisfying (I1)–(I3). Then every prefix of
the block ends with `r ≥ 1`, `s ≥ 1`.

Proof. `r ↦ (2r+1)/3 ≥ 1` whenever `r ≥ 1`, step by step. For `s`:
`P` sends `s+1 ↦ (2/3)(s+1)` and decreases `v₃(s+1)` by exactly 1
(`s + 1 > 0` by (I1)); validity of all `k` steps therefore gives
`v₃(s_before + 1) ≥ k`. Write `s_before + 1 = m/2^a` as in (I3);
`v₃(m) ≥ k`, so `3^k | m` and `m ≥ 3^k`. Also `s_before + 1 ≤ 2α`
since `s = 2α − r` and `r ≥ 1`. Two cases.

- **`a = 0`:** `s_after + 1 = (2/3)^k (s_before + 1) = (2/3)^k m
  ≥ (2/3)^k 3^k = 2^k ≥ 2`, so `s_after ≥ 1`.
- **`a > 0`:** then `B > C ≥ 0` and `a = B − C`, so
  `m = 2^a (s_before + 1) ≤ 2^{B−C} · 2α
      = 2^{B−C+1} · 2^C (3/2)^B = 2·3^B`.
  With `3^k ≤ m ≤ 2·3^B` we get `k ≤ B` (else `3^k ≥ 3^{B+1} >
  2·3^B`). By (I2) after the block,
  `s_after + 1 ≥ 2(3/2)^{L−k}` and `L − k = C + B − k ≥ C ≥ 0`,
  so `s_after + 1 ≥ 2`, `s_after ≥ 1`.

Applying the same argument to each prefix length `k' ≤ k` (validity
of `k'` steps gives `v₃(s_before+1) ≥ k'`) gives (I1) throughout the
block. ∎

Induction over blocks (initial `O^b`, then alternating `D`/`P` blocks)
gives (I1) at every prefix of the reduced word, hence at the end of
the original word. `α = (r+s)/2 ≥ 1`. ∎ (Theorem 1)

Remark. The proof never uses a bound on excursion `α`, on `β`, or on
word length. The two places where τ = (−1, 1) is used are exactly:
`O` fixes `r = 1` and `P` is initially invalid (block structure, §2),
and the initial values `r = s = 1` giving (I2) with equality. The
`a > 0` case of Lemma 3 is where a large `P` block is priced: it can
only occur when `B` is large, i.e. after a long initial `O` block,
and then `k ≤ B` keeps `B_after ≥ 0` in that case; when `a = 0`
(`B ≤ C`, including all `B < 0`), integrality of `s+1` and
`3^k | (s+1)` already force `s_after ≥ 1`.

## 4. Finite-atlas consequence: shrink factor near τ is exactly 1

**Corollary 4 (no uniform orbit-only shrink near τ).** There is no
`ρ < 1` and no finite family of orbit-only templates covering a
neighbourhood `U` of τ in `{τ ∈ ℤ₂×ℤ₃ : τ₃ ≡ 1 (mod 3)}` with every
template slope `≤ ρ`. Indeed the template whose validity class
contains τ is valid at τ, so its slope is `≥ 1` by Theorem 1. The
orbit-only shrink factor near τ is exactly `1`, attained by the empty
template. This closes the ML-SHRINK direction of LOWCOST §6: a finite
atlas does **not** shrink by any factor `< 1` near τ, and by LOWCOST
Theorem 4 bounded-lookahead budget near τ is `Ω(Kz)` with the
surviving class containing a neighbourhood of τ
(`t ≡ −1 (mod 2^p)`, `t ≡ 1 (mod 3^q)`, relative density
`3/(2^p 3^q)` for the neighbourhood in question).

**Corollary 5 (first-gate slope near τ is `≥ 1/9`).** Let a
gate-inclusive template be valid at τ, starting from `x = t`, and
consider its first gate. The orbit-only prefix before that gate has
slope `α ≥ 1` by Theorem 1. If the gate is `G` (gate value `c = x`),
gate slope is `α ≥ 1`. If the gate is `g` (gate value
`c = (x_before+1)/9`), gate slope is `α/9 ≥ 1/9`. Hence every
template valid at τ pays a first gate `c ≥ t/9 + O(1)`; no tame
adapter has gate slope `ε < 1/9` on any neighbourhood of τ, and
`o(t)` first gates near τ are impossible — not merely expensive in
lookahead (LOWCOST Theorems 2–3) but obstructed at τ itself. The
known gate-first example `ODDgOH^k` (gate slope `2/3`, LOWCOST §1)
sits strictly above this floor; whether gate slope can approach
`1/9` near τ (orbit slope `α → 1` with `g`-validity
`x_before ≡ 8 (mod 81)` at τ) is the next exact question, replacing
ML-SHRINK. It does not affect the `Ω(Kz)` budget conclusion near τ.

## 5. Dichotomy scope for general profinite τ

Exact quantifiers. For `τ = (τ₂, τ₃) ∈ ℤ₂ × ℤ₃` define
`α*(τ) = inf{α(w) : w orbit-only word valid at τ}` with validity as
in §0 (`ξ` starts at τ, `H/O` from `ξ₂ mod 2`, `P` from
`ξ₃ mod 3`), `α(w) = 2^A3^B` from move counts. Question: for which τ
is `α*(τ) < 1` (equivalently, some valid word has
`(#D−#H) + (#O−#P)·log₂(3/2) < 0`)?

**Reduced form at general τ (written).** Inverse-pair cancellation
(§1) is τ-independent. Block transitions 1 and 2 of §2 are also
τ-independent (`O` after `D` impossible since `ξ₂` even after `D`;
`H` after `P` impossible since `v₂(ξ₂+1) ≥ 1` after `P`, while `H`
needs `ξ₂` even, i.e. `ξ₂+1` odd). Hence every reduced valid word at
any τ consists of an **O/H phase** (alternating `O`/`H` blocks; the
moves are forced by the parity of `ξ₂`, i.e. this phase is a prefix of
the forward shortcut orbit `T(ξ₂) = ξ₂/2` if even, `(3ξ₂+1)/2` if
odd) followed by a **D/P phase** (alternating `D`/`P` blocks), with
the switch via `O→D` or `H→P`, or either phase empty. No return from
D/P phase to O/H phase is possible. Therefore:

`α*(τ) < 1` iff there exists `n ≥ 0` (length of O/H phase, a prefix
of the `T`-orbit of `τ₂`, ending in `O` if the switch is via `D`, in
`H` if via `P`) and a D/P word valid at the evolved `ξ₃`, with total
log-slope `< 0`.

This is an exact characterisation, but not a closed-form dichotomy:
it couples the parity sequence of the `T`-orbit of `τ₂` (odd-step
density vs `log₃2 ≈ 0.631` governs O/H-phase slope) with 3-adic
approximation in the D/P phase (`P` block length at `ξ₃` is exactly
`v₃(ξ₃+1)`, so long `P` blocks need `ξ₃` close to `−1` in `ℤ₃`
after `D` scalings). What is proved here:

- **Obstruction point:** `α*(−1, 1) = 1` (Theorem 1). The O/H phase
  collapses (`O` fixes `τ₂ = −1`, `H` never valid), and the D/P phase
  is priced by Lemma 3.
- **Sufficient families for `α*(τ) < 1` (explicit words):**
  `τ₂` even ⇒ `H`, slope `1/2`. `τ₂ ≡ 1 (mod 4)` ⇒ `OH`, slope
  `3/4`. `τ₃ ≡ 2 (mod 3)` ⇒ `P`, slope `2/3` (outside the
  `τ₃ ≡ 1 (mod 3)` locus). `τ₂ = −1`, `τ₃ = −2^{−c}` with `c` odd
  (so `τ₃ ≡ 1 (mod 3)`) ⇒ `D^c P^k`, slope `2^c(2/3)^k → 0`, so
  `α*(τ) = 0`: here `D^c` sends `ξ₃` to `−1`, the `P` fixed point.
  `τ₃ = 1`, `τ₂ = 3` ⇒ `OOHHH`, slope `9/32`.
- **Not claimed:** a dichotomy "`α*(τ) < 1` iff `τ ≠ (−1,1)`". That
  is false to assert without proof: `τ₂` with `T`-orbit odd-step
  density `≥ log₃2` on every prefix (such `τ₂ ≠ −1` exist, since
  `τ₂ ↦` parity sequence is a bijection `ℤ₂ → {0,1}^ℕ`) never
  shrinks in the O/H phase, and whether the D/P phase then shrinks
  depends on the evolved `ξ₃`, i.e. on Diophantine approximation of
  `τ₃`, not only on `τ ≠ (−1,1)`. Full classification of
  `{τ : α*(τ) < 1}` is the residual; the reduced-form
  characterisation above is its exact statement. For the adapter
  problem only the locus `τ₃ ≡ 1 (mod 3)` and the point `τ = (−1,1)`
  are needed, and there the obstruction is complete (Corollaries
  4–5).

## 6. Certification

- **Written proof:** Theorem 1 (ML-SHRINK, `α*(τ) = 1`), Corollaries
  4–5, reduced-form characterisation in §5. Not Lean-checked in this
  front; the proof is elementary (word reduction + block structure +
  invariants (I1)–(I3) + Lemma 3) and is stated so each step is
  formalisable: the only non-algebraic inputs are `r ∈ ℤ₂`,
  `s ∈ ℤ₃` preservation and `v₃(s+1) ≥ k` from `P`-block validity.
- **Computational, exact arithmetic, exit 0:** `verify_mlshrink.py` —
  inverse-pair return and automatic `OP/PO` validity on samples; BFS
  over valid words at τ with excursion caps `α ≤ 64/1024/4096`
  (252 / 2,816 / 12,389 states, matching LOWCOST §6 counts) checking
  reduced form `O^b + D/P` blocks, (I1)–(I3), and `α ≥ 1` on every
  reached state. Finite verification of proof structure only; no
  capped claim is used in the proof.
- **Not claimed:** classification of `{τ : α*(τ) < 1}` for general τ
  (§5 residual); sharpness of the `1/9` first-gate floor
  (Corollary 5); any statement about gate-inclusive shrink after a
  paid gate (known possible, LOWCOST §1); O-8 / consumability of
  charts (front 3: consumption iff gate cost `<` consuming stage —
  Corollary 5 bounds gate cost near τ from below, hence bounds every
  consuming stage from below there).

## 7. What flips next

ML-SHRINK is closed in the obstruction direction. The finite-atlas
shrink factor near τ is exactly `1` orbit-only (Corollary 4); the
next exact quantities are (i) sharpness of the first-gate floor
`1/9` near τ (can gate slope approach `1/9`, i.e. orbit slope
`α → 1` with `g`-validity at τ, or is the true floor higher, e.g.
the known `2/3`?), and (ii) the general-τ classification in §5.
Neither affects the adapter budget conclusion near τ: first gate
`Ω(t)`, budget `Ω(Kz)` on a neighbourhood of τ, consumable only at
stages above that budget (front 3 discipline).
