import Mathlib

/-- The exploded engine: definitions and statement pins for the Collatz
conjecture, decomposed by component (see ENGINE.md).

Everything in this file is a DEFINITION or a statement PIN (a `Prop`-valued
definition). Nothing here is claimed proved: the proofs live on the PP-0008
research branch (Svyable/postprint, PR #12) and port here as PRs as their
Lean certification lands. The pins exist so the engine's components have
exact Lean statements before the proofs arrive — spec first.

Status key: [DEF] definition only · [PIN] statement pinned, proof pending ·
[OPEN] the statement itself is still being pinned. -/

/-! ### Component 1 — Core engine -/

/-- [DEF] The shortcut Collatz map: halve evens, send odd `n` to `(3n+1)/2`. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- [DEF] The climb decomposition: an odd start `n` writes as `n = 2^r * u - 1`
    with `u` odd and `r ≥ 1`. `r` is the length of the initial climb. -/
structure Climb where
  r : ℕ
  u : ℕ
  hr : 1 ≤ r
  hu : u % 2 = 1

/-- [DEF] The starting value of a climb. -/
def Climb.value (c : Climb) : ℕ := 2 ^ c.r * c.u - 1

/-- [DEF] The halving count after the opening climb: `g = v₂(3^r * u - 1)`. -/
def halvingCount (r u : ℕ) : ℕ := Nat.factorization (3 ^ r * u - 1) 2

/-- [DEF] `n` reaches 1 under the shortcut map. -/
def reachesOne (n : ℕ) : Prop := ∃ m : ℕ, collatzStep^[m] n = 1

/-- [DEF] `n` is nonterminating: its orbit never reaches 1. This covers BOTH
    obligations — divergence (escape) and nontrivial cycles — in one notion. -/
def nonterminating (n : ℕ) : Prop := ¬ reachesOne n

/-- [PIN] Unrestricted Collatz: every positive `n` reaches 1. This is the same
    statement as `CollatzConjecture.collatz_conjecture` in formal-conjectures
    (`FormalConjectures/Wikipedia/CollatzConjecture.lean`, standard iteration
    formulation); no duplicate is intended — this is the engine's own copy of
    the target. -/
def collatzConjecture : Prop := ∀ n : ℕ, 0 < n → reachesOne n

/-! ### Component 2 — Coalescence -/

/-- [PIN] Arbitrary-climb coalescence (PP-0008, commit `6cce04ff`): if `g ≥ 2`,
    the trajectories of `n` and `m = (n-1)/2` meet after `r+2` resp. `r+1`
    steps, at `(3^r * u - 1) / 4`. -/
def coalescenceStatement : Prop :=
  ∀ (r u : ℕ), 1 ≤ r → u % 2 = 1 → 2 ≤ halvingCount r u →
    let n := 2 ^ r * u - 1
    let m := (n - 1) / 2
    collatzStep^[r + 2] n = collatzStep^[r + 1] m ∧
    collatzStep^[r + 2] n = (3 ^ r * u - 1) / 4

/-- [PIN] Chain collapse (PP-0008, commit `723090fa`): for `g = 1`, `r ≥ 2`,
    the whole subsequent chain of single-climb, single-halving blocks collapses
    into one identity, with `h = v₂(3^(r-1) * u - 1)` and
    `w = (3^(r-1) * u - 1) / 2^h`. The `j`-range is pinned from the commit;
    the certification port proves (or corrects) the exact bound. -/
def chainCollapseStatement : Prop :=
  ∀ (r u : ℕ), 2 ≤ r → u % 2 = 1 → halvingCount r u = 1 →
    let h := Nat.factorization (3 ^ (r - 1) * u - 1) 2
    let w := (3 ^ (r - 1) * u - 1) / 2 ^ h
    ∀ j : ℕ, j ≤ (h - 2) / 2 →
      collatzStep^[r + 1 + 2 * j] (2 ^ r * u - 1) =
        1 + 3 ^ (j + 1) * 2 ^ (h - 1 - 2 * j) * w

/-- [DEF] The G-chain for a two-climb, one-halving block: `G(x) = (9x+5)/8`. -/
def gChainRat (x : ℚ) : ℚ := (9 * x + 5) / 8

/-- [PIN] G-chain compression (PP-0008, commit `723090fa`):
    `G^ℓ(x) + 5 = (9/8)^ℓ * (x+5)`, with maximal chain length
    `ℓ = ⌊(v₂(x+5) − 1)/3⌋`. -/
def gChainStatement : Prop :=
  ∀ (x : ℚ) (ℓ : ℕ), gChainRat^[ℓ] x + 5 = (9 / 8 : ℚ) ^ ℓ * (x + 5)

/-! ### Component 3 — Bridge -/

/-- [PIN] Odd-h meeting identity (PP-0008, commit `723090fa`): for odd `h`,
    with `m = 3^(k+1) * w` and `k = ⌊(h-2)/2⌋`, the orbit of `n` meets the
    orbit of `m`: `T^(r+2k+4)(n) = T(m)`. For even `h`, the prior coalescence
    supplies the bridge whenever the exit has ≥ 2 halvings. -/
def oddMeetingStatement : Prop :=
  ∀ (r u : ℕ), 2 ≤ r → u % 2 = 1 → halvingCount r u = 1 →
    let h := Nat.factorization (3 ^ (r - 1) * u - 1) 2
    let w := (3 ^ (r - 1) * u - 1) / 2 ^ h
    let k := (h - 2) / 2
    let m := 3 ^ (k + 1) * w
    h % 2 = 1 →
    collatzStep^[r + 2 * k + 4] (2 ^ r * u - 1) = collatzStep m

/-- [OPEN] The surviving exit shape: `h` even, with the exit point
    `y_k = 2m+1` and `g(y_k) = 1`. The SECOND meeting identity — the bridge
    from this exit to a strictly smaller origin — is the open frontier: its
    exact statement is being pinned by the certification work, not invented
    here. -/
def evenExit (r u : ℕ) : Prop :=
  2 ≤ r ∧ u % 2 = 1 ∧ halvingCount r u = 1 ∧
  (Nat.factorization (3 ^ (r - 1) * u - 1) 2) % 2 = 0

/-! ### Component 4 — Minimality -/

/-- [PIN] Least nonterminating origin has `g = 1` after its initial climb.
    (Follows from coalescence: a `g ≥ 2` origin has a smaller nonterminating
    origin `m = (n-1)/2`.) -/
def minimalityStatement : Prop :=
  ∀ n : ℕ, nonterminating n → (∀ m : ℕ, m < n → ¬ nonterminating m) →
    ∀ (r u : ℕ), n = 2 ^ r * u - 1 → 1 ≤ r → u % 2 = 1 → halvingCount r u = 1

/-- [PIN] Low-orbit envelope (PP-0008): if `n` is the least nonterminating
    origin, every odd orbit point `x` with `n ≤ x < 2n+1` has exactly one
    halving after its initial odd climb — otherwise `(x-1)/2 < n` is a smaller
    nonterminating origin. -/
def envelopeStatement : Prop :=
  ∀ n : ℕ, nonterminating n → (∀ m : ℕ, m < n → ¬ nonterminating m) →
    ∀ x : ℕ, n ≤ x → x < 2 * n + 1 → x % 2 = 1 →
    (∃ t : ℕ, collatzStep^[t] n = x) →
    ∀ (r u : ℕ), x = 2 ^ r * u - 1 → 1 ≤ r → u % 2 = 1 → halvingCount r u = 1
