/-! # Backward Method 5 — return-map inversion (Lean slice, spec-first)

Standalone slice: NO Mathlib import (the repo's `Collatz.Engine` imports
Mathlib, so `collatzStep` is restated here verbatim to keep this file
checkable with `lean` alone). Bare `lean` has no `Function.iterate`
notation, so iteration is the local `Tpow` (equal to `collatzStep^[j]`
in the Engine). Validated locally with
`elan run leanprover/lean4:v4.35.0-rc2 lean research/ReturnMapM5.lean`.

Status key: [DEF] definition · [PIN] statement pinned, proof pending ·
[CHECK] `decide`-verified instance (kernel-checked, no sorry, no
native_decide). This file proves NO theorem about the infinite
obstruction: the replay evidence lives in `scripts/return_map_m5.py`,
`scripts/return_map_m5_followup.py`, and
`research/BACKWARD-M5-RETURN-MAP.md`. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Collatz.ReturnMapM5

/-- [DEF] The shortcut Collatz map, verbatim from `Collatz.Engine.collatzStep`. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- [DEF] `Tpow j n` is `collatzStep` applied `j` times to `n`. -/
def Tpow : Nat → Nat → Nat
  | 0, x => x
  | j + 1, x => Tpow j (collatzStep x)

/-- [DEF] The shortcut map on integers (for the rational fixed point `-1`). -/
def collatzStepZ (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- [DEF] The (2;1,4) section: `S = {10 + 144k : k ≥ 0}`.
Marked `@[reducible]` so `decide` can see through it to `Nat.decEq`. -/
@[reducible] def S (n : Nat) : Prop := n % 144 = 10

/-- [DEF] `j` is the first return time of `n` to `S` (first S-hit at `j ≥ 1`).
Bound-first hypothesis order so the universal is `decide`-able. -/
def firstReturnAt (n j : Nat) : Prop :=
  S (Tpow j n) ∧ 1 ≤ j ∧
    ∀ i, i < j → 1 ≤ i → ¬ S (Tpow i n)

/-- [DEF] The return map as a relation: `R n = m` iff the first S-hit is `m`. -/
def ReturnMap (n m : Nat) : Prop := ∃ j, firstReturnAt n j ∧ Tpow j n = m

/-- [DEF] A climbing return: the first return is strictly larger. -/
def ClimbingReturn (n : Nat) : Prop := ∃ m, ReturnMap n m ∧ m > n

/-- [DEF] A descending return: the first return is strictly smaller. -/
def DescendingReturn (n : Nat) : Prop := ∃ m, ReturnMap n m ∧ m < n

/-- [DEF] `n` terminates without ever returning to `S`. -/
def TerminatesWithoutReturn (n : Nat) : Prop :=
  ∃ j, 1 ≤ j ∧ Tpow j n = 1 ∧
    ∀ i, i < j → 1 ≤ i → ¬ S (Tpow i n)

/-- [DEF] Coalescence: the orbits of `n` and `m` meet (at any point, any depths). -/
def Coalesce (n m : Nat) : Prop :=
  ∃ i j, Tpow i n = Tpow j m

/-- [DEF] A climb witness for `n`: a SMALLER section point `m` whose orbit
meets the orbit of `n` at a point `p ≥ n` (the meeting point may be larger
than both starts — the Dec 10 relaxation). This is what the replay tests
for every climbing return. -/
def ClimbWitnessAtSection (n m : Nat) : Prop :=
  m < n ∧ S m ∧
    ∃ i j p, p ≥ n ∧ Tpow i n = p ∧ Tpow j m = p

/-- [DEF] Unpaid at the section: `n ∈ S` has a climbing return and NO climb
witness. An infinite class of such `n` is the coalescence-failure class
(the return-map obstruction); the replay finds none in range. -/
def UnpaidAtSection (n : Nat) : Prop :=
  S n ∧ ClimbingReturn n ∧ ∀ m, ¬ ClimbWitnessAtSection n m

/-- [DEF] An infinite backward chain under the return map. -/
def BackwardChain (f : Nat → Nat) : Prop :=
  ∀ i, ReturnMap (f (i + 1)) (f i)

/-- [DEF] An unpaid backward chain: every link fails to grow (forward
returns along it never descend). -/
def UnpaidBackwardChain (f : Nat → Nat) : Prop :=
  BackwardChain f ∧ ∀ i, f (i + 1) ≤ f i

/-- [PIN] No injective unpaid backward chain exists: a nonincreasing
sequence of naturals stabilizes, so an unpaid chain is eventually
constant, i.e. a fixed point of `R` — a Collatz cycle through `S`.
(Proof pending; the replay finds no unpaid link pattern supporting one.) -/
def NoUnpaidBackwardChain : Prop :=
  ∀ f : Nat → Nat, UnpaidBackwardChain f →
    ∃ N, ∀ i, N ≤ i → f i = f N

/-! ### [CHECK] Instances (kernel-checked by `decide`) -/

/-- [CHECK] `10` terminates in 5 steps without returning to `S`. -/
example : TerminatesWithoutReturn 10 := by
  exact ⟨5, by decide, by decide, by decide⟩

/-- [CHECK] `154` returns to `10` in 12 steps (descending return). -/
example : ReturnMap 154 10 := by
  exact ⟨12, ⟨by decide, by decide, by decide⟩, by decide⟩

/-- [CHECK] `298` returns to `10` in 13 steps. -/
example : ReturnMap 298 10 := by
  exact ⟨13, ⟨by decide, by decide, by decide⟩, by decide⟩

/-- [CHECK] `442` returns to `10` in 69 steps. -/
example : ReturnMap 442 10 := by
  exact ⟨69, ⟨by decide, by decide, by decide⟩, by decide⟩

/-- [CHECK] The doubling path from `10` never re-enters `S` (first 12 steps):
`10 * 2^i mod 144 ≠ 10` for `1 ≤ i ≤ 12`. The general statement follows
from the mod-8 argument (see the research note): `10 * 2^i ≡ 0 mod 8`
for `i ≥ 1` while `10 ≡ 2 mod 8`. -/
example : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].all
    (fun i => (10 * 2 ^ i) % 144 ≠ 10) = true := by decide

/-- [CHECK] The periodic parity word `(1,1)` has fixed point `-1`:
formally consistent over ℤ, not a positive integer. -/
example : collatzStepZ (collatzStepZ (-1)) = -1 := by decide

/-- [CHECK] The periodic parity word `(1,0)` has fixed point `1`
(the 1 ↔ 2 cycle: the only positive-integer periodic parity point). -/
example : Tpow 2 1 = 1 := by decide

/-- [CHECK] Affine identity of the word `(1,0,0)` at `5`:
`T^3(5) = (3·5+1)/8 = 2`. Its fixed point `1/5` is verified exactly
in ℚ by the replay script (`periodic_parity_point`); it is not an
integer, so the word is formally consistent but not positively realizable. -/
example : Tpow 3 5 = 2 := by decide

end Collatz.ReturnMapM5
