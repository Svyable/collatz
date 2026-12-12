/-!
# EC-LCPG census charge floor: concrete loc/ent falsifier core

Stacked on PR #100 (entropy-coupled location-charged paid gate,
head `6abb349`). That package pinned the certificate format
`Φ x = rank x + loc x + ent x`, payment iff `Φ c < Φ B` strictly,
and named the next step: a survivor census assigning concrete
`loc`/`ent`, testing uniform cap + strict charge drop, falsifier
first. This file is the Lean core of that census. **No Collatz,
Residual11, StepOn, or discharge claim; no uniform license is
proved. The concrete charges below are falsified as a non-ray
license: they buy exactly the 29/222 ray population and nothing
for the 193/222 never-ray survivors (census in `check.py`).**

## Concrete charges (profile pair, equal clock `a`)

For `L = 10 + 144k`, `R = 89 + 1296k` (Profile pair, #94/#97),
at equal clock `a` with values `x = T^a L`, `y = T^a R` and
odd-step counts `oL`, `oR`:

* `entDefect oL oR = |oL - (oR + 2)|` — entropy defect. The `+2`
  is the coefficient ratio `1296 / 144 = 9 = 3^2`: affine
  coefficients at a parity-uniform clock match iff `oL = oR + 2`.
* `locInd x y = 0` if `x = y`, else `1` — location mismatch.
  Refined location charge is the value gap `|x - y|` (census).
* `pairCharge = entDefect + locInd`.

## Proved here (core-only, no imports)

* `charge_eq_zero_iff` — charge `0` iff meet + diff `2`, i.e.
  exactly the ray condition of #97 (`ray_necessary`). So this
  concrete `loc`/`ent` instantiation collapses to the ray gate:
  a charge drop *to zero* is ray payment, not a new edge class.
* `charge_pos_of_not_ray` / `weighted_charge_pos_of_not_ray` —
  off-ray, charge is floored at `1`, under any positive
  reweighting of the two charges. Reweighting cannot buy the drop.
* `charge_floor_after_cycle` — once both orbits are in `{1,2}`,
  pair charge is 2-periodic; floored at both entry parities
  (census-certified for the 193) it is floored at every later
  clock. Combined with the finite pre-entry census this is the
  forever floor, the charge analogue of `no_meet_after_cycle`.
* `affine_gap_unbounded` / `capped_affine_gap_slope_zero` /
  `capped_affine_gap_drop_iff_zero` — refined location charge
  (value gap along a parity-uniform progression `k = r + 2^m t`)
  is affine in `t`. Nonzero slope (diff `≠ 2`) is uncapped: no
  uniform cap `K` exists. Capped + drop-to-zero somewhere forces
  the gap identically zero: the ray meet. There is no capped,
  floored-but-dropping affine gap; cap + drop ⟹ ray.
* `ec_floor_unpaid` — tie to PR #100's gate (definitions mirrored
  below): at equal rank, a witness with charge `≥ 1` never pays a
  parent with charge `≤ 1`. The boundary case charge `1 = 1` is
  Φ-equality, unpaid. A floored witness needs a parent charge
  `≥ 2` supplied by the *same* formula; the census shows the
  ray-normalized parent side supplies `0`, so no payment.

Definitions of `collatzStep`/`oddCount`/iterate and the cycle
lemmas are copied in substance from
`research/profile-ray-ceiling/Ceiling.lean` (#97, merged);
`ecPotential`/`ECPaid` mirror `Collatz/EntropyCoupledPaidGate.lean`
(#100). Standalone file, so they are restated, not imported.

## Wall (exact)

A uniform non-ray license needs charges that do **not** factor
through the (meet, odd-diff) state and are not an affine value
gap at a parity-uniform clock, with a cap independent of the
progression parameter and a strict drop at equal rank against a
parent charge produced by the same formula — plus label
invariance under the resulting gate. None of that is proved or
claimed here.
-/

namespace Collatz.ECPGCensus

/-- Iterate, restated (core-only file). -/
def Function.iterate {α : Type} (f : α → α) : Nat → α → α
  | 0 => id
  | n + 1 => Function.iterate f n ∘ f

notation:max f "^[" n "]" => Function.iterate f n

theorem Function.iterate_succ_apply {α : Type} (f : α → α) (n : Nat) (x : α) :
    f^[n + 1] x = f^[n] (f x) := rfl

/-- Syracuse step, as in #94/#97. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Odd-step count of the first `a` iterates starting at `n`. -/
def oddCount : Nat → Nat → Nat
  | _, 0 => 0
  | n, a + 1 => (if n % 2 = 0 then 0 else 1) + oddCount (collatzStep n) a

/-- Entropy defect: distance of the odd-count difference from
the ray value `2` (coefficient ratio `9 = 3^2`). -/
def entDefect (oL oR : Nat) : Nat :=
  (oL - (oR + 2)) + ((oR + 2) - oL)

/-- Location mismatch indicator. -/
def locInd (x y : Nat) : Nat :=
  if x = y then 0 else 1

/-- Concrete pair charge at equal clock. -/
def pairCharge (x y : Nat) (a : Nat) : Nat :=
  entDefect (oddCount x a) (oddCount y a)
    + locInd (collatzStep^[a] x) (collatzStep^[a] y)

/-- Charge zero is exactly the ray condition: equal-clock meet
with odd-count difference `2`. This concrete `loc`/`ent` pair
therefore collapses to the ray gate; drop-to-zero buys no
non-ray survivor. -/
theorem charge_eq_zero_iff {x y a : Nat} :
    pairCharge x y a = 0 ↔
      collatzStep^[a] x = collatzStep^[a] y
        ∧ oddCount x a = oddCount y a + 2 := by
  unfold pairCharge entDefect locInd
  by_cases h : collatzStep^[a] x = collatzStep^[a] y <;> simp [h] <;> omega

/-- Falsifier floor: off the ray condition, charge is at least
`1` at that clock. -/
theorem charge_pos_of_not_ray {x y a : Nat}
    (h : ¬ (collatzStep^[a] x = collatzStep^[a] y
      ∧ oddCount x a = oddCount y a + 2)) :
    1 ≤ pairCharge x y a := by
  rcases Nat.eq_zero_or_pos (pairCharge x y a) with h0 | hpos
  · exact absurd (charge_eq_zero_iff.mp h0) h
  · exact hpos

/-- Reweighting cannot buy the drop: with both weights positive,
weighted charge is still floored at `1` off-ray, and zero only
on-ray. -/
theorem weighted_charge_pos_of_not_ray {x y a wE wL : Nat}
    (hwE : 1 ≤ wE) (hwL : 1 ≤ wL)
    (h : ¬ (collatzStep^[a] x = collatzStep^[a] y
      ∧ oddCount x a = oddCount y a + 2)) :
    1 ≤ wE * entDefect (oddCount x a) (oddCount y a)
      + wL * locInd (collatzStep^[a] x) (collatzStep^[a] y) := by
  have hfloor := charge_pos_of_not_ray h
  unfold pairCharge at hfloor
  rcases Nat.eq_zero_or_pos (entDefect (oddCount x a) (oddCount y a)) with he | he
  · have hl : locInd (collatzStep^[a] x) (collatzStep^[a] y) = 1 := by
      unfold locInd at hfloor ⊢
      by_cases hxy : collatzStep^[a] x = collatzStep^[a] y <;>
        simp [hxy] at hfloor ⊢
      omega
    rw [he, hl]
    simp
    omega
  · have hprod : 1 ≤ wE * entDefect (oddCount x a) (oddCount y a) :=
      Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
    omega

theorem iterate_add_apply (f : Nat → Nat) (a b x : Nat) :
    f^[a + b] x = f^[b] (f^[a] x) := by
  induction a generalizing x with
  | zero => simp [Function.iterate]
  | succ n ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega,
      Function.iterate_succ_apply, ih, Function.iterate_succ_apply]

theorem oddCount_add (x a b : Nat) :
    oddCount x (a + b) = oddCount x a + oddCount (collatzStep^[a] x) b := by
  induction a generalizing x with
  | zero => simp [oddCount, Function.iterate]
  | succ n ih =>
    have e1 : oddCount x (n + 1 + b)
        = (if x % 2 = 0 then 0 else 1) + oddCount (collatzStep x) (n + b) := by
      rw [show n + 1 + b = (n + b) + 1 by omega]; rfl
    have e2 : oddCount x (n + 1)
        = (if x % 2 = 0 then 0 else 1) + oddCount (collatzStep x) n := rfl
    have hstep : collatzStep^[n + 1] x = collatzStep^[n] (collatzStep x) := rfl
    rw [e1, e2, ih, hstep]
    omega

/-- Cycle facts: `T 1 = 2`, `T 2 = 1`; each 2 steps add exactly
one odd count (from #97). -/
theorem cycle_two_step {x : Nat} (hx : x = 1 ∨ x = 2) :
    collatzStep^[2] x = x ∧ oddCount x 2 = 1 := by
  rcases hx with rfl | rfl <;> decide

theorem cycle_periodic {x : Nat} (hx : x = 1 ∨ x = 2) (t : Nat) :
    collatzStep^[2 * t] x = x ∧ oddCount x (2 * t) = t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have h2 := cycle_two_step hx
    constructor
    · rw [show 2 * (t + 1) = 2 * t + 2 by omega,
        iterate_add_apply, ih.1, h2.1]
    · rw [show 2 * (t + 1) = 2 * t + 2 by omega,
        oddCount_add, ih.1, ih.2, h2.2]

/-- Pair charge is 2-periodic after cycle entry: values repeat
and both odd counts gain the same `t`, so the entropy defect is
unchanged. -/
theorem charge_periodic_after_entry {x y A : Nat}
    (hx : collatzStep^[A] x = 1 ∨ collatzStep^[A] x = 2)
    (hy : collatzStep^[A] y = 1 ∨ collatzStep^[A] y = 2)
    (t : Nat) :
    pairCharge x y (A + 2 * t) = pairCharge x y A := by
  have hxv : collatzStep^[A + 2 * t] x = collatzStep^[A] x := by
    rw [iterate_add_apply, (cycle_periodic hx t).1]
  have hyv : collatzStep^[A + 2 * t] y = collatzStep^[A] y := by
    rw [iterate_add_apply, (cycle_periodic hy t).1]
  have hxo : oddCount x (A + 2 * t) = oddCount x A + t := by
    rw [oddCount_add, (cycle_periodic hx t).2]
  have hyo : oddCount y (A + 2 * t) = oddCount y A + t := by
    rw [oddCount_add, (cycle_periodic hy t).2]
  unfold pairCharge entDefect
  rw [hxv, hyv, hxo, hyo]
  omega

/-- One step from the cycle stays in the cycle. -/
theorem step_mem_cycle {x : Nat} (hx : x = 1 ∨ x = 2) :
    collatzStep x = 1 ∨ collatzStep x = 2 := by
  rcases hx with rfl | rfl <;> decide

/-- Forever floor: if pair charge is floored at both entry
parities `A` and `A + 1`, it is floored at every clock `a ≥ A`.
The census certifies the two entry hypotheses (and every
pre-entry clock) for the 193 never-ray survivors. -/
theorem charge_floor_after_cycle {x y A : Nat}
    (hx : collatzStep^[A] x = 1 ∨ collatzStep^[A] x = 2)
    (hy : collatzStep^[A] y = 1 ∨ collatzStep^[A] y = 2)
    (h0 : 1 ≤ pairCharge x y A)
    (h1 : 1 ≤ pairCharge x y (A + 1))
    {a : Nat} (ha : A ≤ a) :
    1 ≤ pairCharge x y a := by
  obtain ⟨t, ht⟩ : ∃ t, a = A + 2 * t ∨ a = A + 2 * t + 1 :=
    ⟨(a - A) / 2, by omega⟩
  rcases ht with rfl | rfl
  · rwa [charge_periodic_after_entry hx hy]
  · have hx1 : collatzStep^[A + 1] x = 1 ∨ collatzStep^[A + 1] x = 2 := by
      rw [show A + 1 = A + 1 from rfl, iterate_add_apply]
      have : collatzStep^[1] (collatzStep^[A] x)
          = collatzStep (collatzStep^[A] x) := rfl
      rw [this]
      exact step_mem_cycle hx
    have hy1 : collatzStep^[A + 1] y = 1 ∨ collatzStep^[A + 1] y = 2 := by
      rw [iterate_add_apply]
      have : collatzStep^[1] (collatzStep^[A] y)
          = collatzStep (collatzStep^[A] y) := rfl
      rw [this]
      exact step_mem_cycle hy
    have hgoal : A + 2 * t + 1 = (A + 1) + 2 * t := by omega
    rw [hgoal, charge_periodic_after_entry hx1 hy1]
    exact h1

/-- Absolute value on `Int`, restated (core-only file; the
`|` notation is Mathlib). -/
def gapAbs (z : Int) : Int := if 0 ≤ z then z else -z

theorem gapAbs_of_nonneg {z : Int} (hz : 0 ≤ z) : gapAbs z = z := by
  unfold gapAbs; rw [ite_eq_left hz]

theorem gapAbs_of_nonpos {z : Int} (hz : z ≤ 0) : gapAbs z = -z := by
  unfold gapAbs
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]

/-- Affine gap unbounded: a value gap along a parity-uniform
progression with nonzero slope exceeds every uniform cap `K`.
Nonzero slope is exactly diff `≠ 2`. -/
theorem affine_gap_unbounded {A B : Int} (hA : A ≠ 0) (K : Nat) :
    ∃ t : Nat, (K : Int) < gapAbs (A * (t : Int) + B) := by
  refine ⟨K + B.natAbs + 1, ?_⟩
  have ht : ((K + B.natAbs + 1 : Nat) : Int)
      = (K : Int) + (B.natAbs : Int) + 1 := by omega
  have hB : -(B.natAbs : Int) ≤ B ∧ B ≤ (B.natAbs : Int) := by omega
  have hsign : A < 0 ∨ 0 < A := by omega
  rcases hsign with hneg | hpos
  · have hA1 : A ≤ -1 := by omega
    have ht0 : (0 : Int) ≤ ((K + B.natAbs + 1 : Nat) : Int) := by
      exact Int.natCast_nonneg _
    have hmul : A * ((K + B.natAbs + 1 : Nat) : Int)
        ≤ -((K + B.natAbs + 1 : Nat) : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hA1 ht0
      simpa using this
    rw [ht] at hmul ⊢
    have hle : A * ((K : Int) + (B.natAbs : Int) + 1) + B ≤ -((K : Int) + 1) := by
      omega
    have habs : gapAbs (A * ((K : Int) + (B.natAbs : Int) + 1) + B)
        = -(A * ((K : Int) + (B.natAbs : Int) + 1) + B) :=
      gapAbs_of_nonpos (by omega)
    omega
  · have hA1 : (1 : Int) ≤ A := by omega
    have ht0 : (0 : Int) ≤ ((K + B.natAbs + 1 : Nat) : Int) :=
      Int.natCast_nonneg _
    have hmul : ((K + B.natAbs + 1 : Nat) : Int)
        ≤ A * ((K + B.natAbs + 1 : Nat) : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hA1 ht0
      simpa using this
    rw [ht] at hmul ⊢
    have hge : (K : Int) + 1
        ≤ A * ((K : Int) + (B.natAbs : Int) + 1) + B := by omega
    have habs : gapAbs (A * ((K : Int) + (B.natAbs : Int) + 1) + B)
        = A * ((K : Int) + (B.natAbs : Int) + 1) + B :=
      gapAbs_of_nonneg (by omega)
    omega

/-- Uniform cap forces slope zero: a capped affine gap is
constant along the progression. -/
theorem capped_affine_gap_slope_zero {A B : Int} {K : Nat}
    (hcap : ∀ t : Nat, gapAbs (A * (t : Int) + B) ≤ (K : Int)) :
    A = 0 := by
  by_cases hA : A = 0
  · exact hA
  · obtain ⟨t, ht⟩ := @affine_gap_unbounded A B hA K
    have hle := hcap t
    omega

/-- Cap + drop-to-zero ⟹ identically zero gap (the ray meet).
No capped affine location charge drops to zero for a non-ray
class; the only capped dropping gap is the ray itself. -/
theorem capped_affine_gap_drop_iff_zero {A B : Int} {K : Nat} :
    ((∀ t : Nat, gapAbs (A * (t : Int) + B) ≤ (K : Int))
      ∧ ∃ t : Nat, A * (t : Int) + B = 0)
    ↔ A = 0 ∧ B = 0 := by
  constructor
  · rintro ⟨hcap, t, ht⟩
    have hA : A = 0 := capped_affine_gap_slope_zero hcap
    refine ⟨hA, ?_⟩
    rw [hA] at ht
    simpa using ht
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro t
      simp
      exact Int.natCast_nonneg K
    · exact ⟨0, by simp⟩

/-- Constant nonzero gap: floored forever, no drop to zero.
This is the diff-`= 2`, non-meet class (93/222 census group):
capped per class, but the floor is the obstruction. -/
theorem const_gap_floor {B : Int} (hB : B ≠ 0) (t : Nat) :
    (1 : Int) ≤ gapAbs ((0 : Int) * (t : Int) + B) := by
  simp only [Int.zero_mul, Int.zero_add]
  unfold gapAbs
  split <;> omega

/-- PR #100 gate, mirrored: augmented potential. -/
def ecPotential (rank loc ent : Nat → Nat) (x : Nat) : Nat :=
  rank x + loc x + ent x

/-- PR #100 gate, mirrored: strict potential drop pays. -/
def ECPaid (admitted : Nat → Prop) (rank loc ent : Nat → Nat)
    (B c : Nat) : Prop :=
  0 < c ∧ admitted c ∧ ecPotential rank loc ent c < ecPotential rank loc ent B

/-- Floor tie to the gate: at equal rank, a witness whose
concrete charge is floored at `1` never pays a parent of charge
`≤ 1`. Boundary charge `1 = 1` is Φ-equality, unpaid (PR #100
`equality_unpaid`). Payment would require parent charge `≥ 2`
from the same formula; ray-normalized parent charge is `0`. -/
theorem ec_floor_unpaid {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c : Nat}
    (hr : rank c = rank B)
    (hc : 1 ≤ loc c + ent c)
    (hB : loc B + ent B ≤ 1) :
    ¬ ECPaid admitted rank loc ent B c := by
  intro h
  have hlt := h.2.2
  unfold ecPotential at hlt
  omega

/-- Positive control: meet + diff 2 has charge 0 (ray class). -/
example : entDefect 5 3 + locInd 7 7 = 0 := by decide

/-- Falsifier control: diff 2 but values apart (gap-1 near-meet,
the 93-group shape) has charge exactly 1 — floored, unpaid
against a ray-normalized parent. -/
example : entDefect 5 3 + locInd 8 7 = 1 := by decide

/-- Boundary control: diff 2 at opposite cycle points `(1, 2)`
(the 3 boundary survivors of #97) has charge exactly 1. -/
example : entDefect 5 3 + locInd 1 2 = 1 := by decide

/-- Falsifier control: meet with wrong diff is floored by the
entropy defect alone (no such clock occurs pre-entry in the
222 census; the floor is structural, not census luck). -/
example : entDefect 4 3 + locInd 7 7 = 1 := by decide

#print axioms charge_eq_zero_iff
#print axioms charge_pos_of_not_ray
#print axioms weighted_charge_pos_of_not_ray
#print axioms charge_periodic_after_entry
#print axioms charge_floor_after_cycle
#print axioms affine_gap_unbounded
#print axioms capped_affine_gap_slope_zero
#print axioms capped_affine_gap_drop_iff_zero
#print axioms const_gap_floor
#print axioms ec_floor_unpaid

end Collatz.ECPGCensus
