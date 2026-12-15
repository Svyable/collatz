/-! # Orbit-join telescope: clock offset = stride-valuation difference

Sven, Dec 11: an exact orbit join between affine rays has clock offset
equal to the difference of the stride valuations; stacked joins
telescope; an intermediate stride can help find a route, but pure
orbit joins cannot buy net asynchrony between the Profile214 arms.
A rank-paid comparison is a different edge type, not a bound identity.

Formalized here, exact and core-only: the valuation bookkeeping.
A uniform word in moves `D` (double), `H` (halve), `O` (`(3x+1)/2`),
`P` (`(2x-1)/3`) multiplies the affine stride `s` by `2`, `1/2`,
`3/2`, `2/3` respectively, so the stride valuations
`(E2, E3) = (v2 s, v3 s)` change by the table `dE2/dE3` below
(`D: (+1,0)`, `H: (-1,0)`, `O: (-1,+1)`, `P: (+1,-1)`), as long as
the word is uniform on the ray's parameter class (the validity
conditions are what `Arm2Falsifier.lean` and its predecessors check
per word; this file proves the bookkeeping for every word).

Theorems:
* `wordE2_append` / `wordE3_append`: offsets add under stacking.
* `telescope`: if join `i` has offset `rays (i+1) - rays i` (one
  valuation coordinate), the stacked offset over `n` joins is
  `rays n - rays 0`. Instantiated for both coordinates
  (`telescope2`, `telescope3`); `prefix_offset` is the same statement
  at an intermediate stage: partial offsets are forced by the
  intermediate ray, however large the excursion.
* `closed_loop_no_asynchrony`: if the last ray has the same stride
  valuations as the first, total offset is `0`. Pure orbit joins buy
  no net asynchrony; any net clock gain must come from an edge that
  is not an orbit join (e.g. a rank-paid comparison, whose licence is
  a separate logical obligation, not this identity).
* Counts: `wordE2 = #D - #H - #O + #P`, `wordE3 = #O - #P`; hence a
  word with the arm-2 offset `(9, -4)` has `#P = #O + 4` and
  `#D = #H + 5` (`arm2_counts`).
* Arm-2 instances: start stride `6561 = 3^8`, valuations `(0, 8)`;
  target stride `41472 = 2^9 * 3^4`, valuations `(9, 4)`; offset
  `(9, -4)`. Both falsifier words (and the earlier `7 mod 8` word)
  have exactly this offset, by computation, however deep their
  intermediate `E2` excursion (`-11`, `-9`): the excursion is route
  choice, the net is forced. This is why the census caps on `E2`
  were not an invariant: nothing in the telescope bounds the
  intermediate stride.

Scope: this is valuation bookkeeping for orbit joins. It does not
prove any word valid, does not bound word length or intermediate
values, and says nothing about rank-paid edges beyond type
separation: they are not `Move` words, so the identity does not
apply to them. Standard axioms only.
-/

namespace Telescope

/-- Label-preserving orbit moves. -/
inductive Move where
  | D : Move
  | H : Move
  | O : Move
  | P : Move
deriving DecidableEq, Repr

open Move

/-- Change in `v2` of the affine stride. -/
def dE2 : Move → Int
  | D => 1
  | H => -1
  | O => -1
  | P => 1

/-- Change in `v3` of the affine stride. -/
def dE3 : Move → Int
  | D => 0
  | H => 0
  | O => 1
  | P => -1

/-- Total `v2`-stride offset of a word: its clock offset in the
2-adic coordinate. -/
def wordE2 : List Move → Int
  | [] => 0
  | m :: w => dE2 m + wordE2 w

/-- Total `v3`-stride offset of a word. -/
def wordE3 : List Move → Int
  | [] => 0
  | m :: w => dE3 m + wordE3 w

theorem wordE2_append (w v : List Move) :
    wordE2 (w ++ v) = wordE2 w + wordE2 v := by
  induction w with
  | nil => simp [wordE2]
  | cons m w ih => simp [wordE2, ih]; omega

theorem wordE3_append (w v : List Move) :
    wordE3 (w ++ v) = wordE3 w + wordE3 v := by
  induction w with
  | nil => simp [wordE3]
  | cons m w ih => simp [wordE3, ih]; omega

/-- Adjacent inverse pairs have zero offset in both coordinates:
deleting them changes neither endpoint valuations nor net clock. -/
theorem inverse_pair_offset :
    wordE2 [D, H] = 0 ∧ wordE2 [H, D] = 0 ∧
    wordE2 [O, P] = 0 ∧ wordE2 [P, O] = 0 ∧
    wordE3 [D, H] = 0 ∧ wordE3 [H, D] = 0 ∧
    wordE3 [O, P] = 0 ∧ wordE3 [P, O] = 0 := by
  decide

/-- Stacked offset of the first `n` joins, for a valuation-coordinate
offset function `f`. -/
def sumOffset (f : List Move → Int) (ws : Nat → List Move) : Nat → Int
  | 0 => 0
  | n + 1 => sumOffset f ws n + f (ws n)

/-- Telescope, one coordinate: if every join's offset is the
difference of consecutive ray valuations, the stacked offset is the
difference of the endpoint valuations. Intermediate rays cancel. -/
theorem telescope (f : List Move → Int) (rays : Nat → Int)
    (ws : Nat → List Move)
    (h : ∀ i, f (ws i) = rays (i + 1) - rays i) (n : Nat) :
    sumOffset f ws n = rays n - rays 0 := by
  induction n with
  | zero => simp [sumOffset]
  | succ n ih =>
    have : sumOffset f ws (n + 1) = sumOffset f ws n + f (ws n) := rfl
    rw [this, ih, h n]
    omega

theorem telescope2 (rays : Nat → Int) (ws : Nat → List Move)
    (h : ∀ i, wordE2 (ws i) = rays (i + 1) - rays i) (n : Nat) :
    sumOffset wordE2 ws n = rays n - rays 0 :=
  telescope wordE2 rays ws h n

theorem telescope3 (rays : Nat → Int) (ws : Nat → List Move)
    (h : ∀ i, wordE3 (ws i) = rays (i + 1) - rays i) (n : Nat) :
    sumOffset wordE3 ws n = rays n - rays 0 :=
  telescope wordE3 rays ws h n

/-- Intermediate stride: the partial offset after `i` joins is forced
to be `rays i - rays 0`. An intermediate ray may sit far away
(large excursion, useful for finding a route); it cannot change
what the remaining joins must repay. -/
theorem prefix_offset (f : List Move → Int) (rays : Nat → Int)
    (ws : Nat → List Move)
    (h : ∀ i, f (ws i) = rays (i + 1) - rays i) (i : Nat) :
    sumOffset f ws i = rays i - rays 0 :=
  telescope f rays ws h i

/-- Pure orbit joins buy no net asynchrony: a stack of joins whose
last ray has the same stride valuation as the first has total
offset `0`, in either coordinate, regardless of intermediate
excursions. Net clock gain requires a non-orbit-join edge. -/
theorem closed_loop_no_asynchrony (f : List Move → Int)
    (rays : Nat → Int) (ws : Nat → List Move)
    (h : ∀ i, f (ws i) = rays (i + 1) - rays i) (n : Nat)
    (hclose : rays n = rays 0) :
    sumOffset f ws n = 0 := by
  rw [telescope f rays ws h n, hclose]
  omega

/-- Move counts in a word. -/
def count (m : Move) : List Move → Nat
  | [] => 0
  | x :: w => (if x = m then 1 else 0) + count m w

theorem wordE2_eq_counts (w : List Move) :
    wordE2 w = (count D w : Int) - count H w - count O w + count P w := by
  induction w with
  | nil => simp [wordE2, count]
  | cons m w ih =>
    cases m <;> simp [wordE2, count, dE2, ih] <;> omega

theorem wordE3_eq_counts (w : List Move) :
    wordE3 w = (count O w : Int) - count P w := by
  induction w with
  | nil => simp [wordE3, count]
  | cons m w ih =>
    cases m <;> simp [wordE3, count, dE3, ih] <;> omega

/-- Any word with the arm-2 offset `(9, -4)` has four more `P` than
`O` and five more `D` than `H`, whatever its length or excursion. -/
theorem arm2_counts (w : List Move)
    (h2 : wordE2 w = 9) (h3 : wordE3 w = -4) :
    count P w = count O w + 4 ∧ count D w = count H w + 5 := by
  have e2 := wordE2_eq_counts w
  have e3 := wordE3_eq_counts w
  rw [h2] at e2
  rw [h3] at e3
  constructor <;> omega

/-- Arm-2 stride valuations: start `6561 = 3^8`, target
`41472 = 2^9 * 3^4`, so the forced clock offset is `(9, -4)`. -/
theorem arm2_strides : 6561 = 3 ^ 8 ∧ 41472 = 2 ^ 9 * 3 ^ 4 := by
  decide

/-- The `j ≡ 2 (mod 8)` falsifier word has offset `(9, -4)`. -/
theorem falsifier2_offset :
    wordE2 [H, H, H, O, O, H, H, O, O, H, H, P, D, D, D, D, D, D, D,
      P, P, P, D, D, D, P, D, P, P, D, P] = 9 ∧
    wordE3 [H, H, H, O, O, H, H, O, O, H, H, P, D, D, D, D, D, D, D,
      P, P, P, D, D, D, P, D, P, P, D, P] = -4 := by
  decide

/-- The `j ≡ 3 (mod 8)` falsifier word has offset `(9, -4)`. -/
theorem falsifier3_offset :
    wordE2 [O, H, O, H, H, H, H, H, O, D, D, P, P, P, D, D, D, D, D,
      D, D, P, D, P, P, D, P] = 9 ∧
    wordE3 [O, H, O, H, H, H, H, H, O, D, D, P, P, P, D, D, D, D, D,
      D, D, P, D, P, P, D, P] = -4 := by
  decide

/-- The earlier `j ≡ 7 (mod 8)` word has the same forced offset. -/
theorem arm2_7mod8_offset :
    wordE2 [O, H, H, P, D, D, D, D, D, P, D, P, P, D, P] = 9 ∧
    wordE3 [O, H, H, P, D, D, D, D, D, P, D, P, P, D, P] = -4 := by
  decide

end Telescope

#print axioms Telescope.telescope
#print axioms Telescope.closed_loop_no_asynchrony
#print axioms Telescope.arm2_counts
#print axioms Telescope.falsifier2_offset
#print axioms Telescope.falsifier3_offset
