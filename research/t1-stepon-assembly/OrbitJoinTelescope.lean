/-! # Orbit-join clock offsets telescope (exact algebra)

Sharpening (Sven, 2026-12-11): an exact orbit join between affine
rays carries a clock offset equal to the difference of the stride
valuations; stacking joins telescopes, so an intermediate stride
can help *find* a route but pure orbit joins cannot buy net
asynchrony — a stack returning to its starting stride has total
offset zero (the Profile214 two-arm situation). A rank-paid
comparison is a different edge type, not a bound identity: it is
licensed by agreement-below at strictly smaller sparse rank
(`TriplingAgreementBelowWith`), not by any offset equation.

Formalized here, core-only Lean, exact labels:
* `clockOffset e₁ e₂ = e₂ - e₁` for stride valuations `e₁ e₂`
  (integers; a ray with stride `2^e * odd` has valuation `e`).
* Three-ray telescope: the intermediate valuation cancels.
* List telescope: total offset of a stack of joins is
  last valuation minus first valuation.
* No net asynchrony: a cyclic stack (last = first) totals zero,
  whatever intermediate strides were used to find the route.
* Minimax, not sum: the rank cost of a paid-anchor path is the
  maximum anchor rank on the path (`pathRank`); appending an anchor
  of rank `≤` the current maximum does not raise the cost. This is
  the accounting behind the anchor example
  `339562 → 3056057` via paid anchors `170938, 11386` (joins at
  `407, 17, 71`): cost `max`, not sum. Finite-test label: the
  example's joins are computational (see `anchor_minimax.py`);
  no Residual11 discharge is claimed from it.

The per-join arithmetic input (an exact join's clock offset
equals the stride-valuation difference) is proved in the final
section below (`join_balance` / `join_clock_offset`), in
cross-multiplied parity-word landing form. No Collatz statement. -/

namespace OrbitJoin

/-- Clock offset of an exact join from a ray of stride valuation
`e₁` to a ray of stride valuation `e₂`. -/
def clockOffset (e₁ e₂ : Int) : Int := e₂ - e₁

/-- Three-ray telescope: the intermediate stride valuation cancels.
An intermediate stride helps find the route; it contributes nothing
to the net offset. -/
theorem clockOffset_telescope3 (e₁ e₂ e₃ : Int) :
    clockOffset e₁ e₂ + clockOffset e₂ e₃ = clockOffset e₁ e₃ := by
  unfold clockOffset; omega

/-- Total offset of a stack of joins along stride valuations
`e₀, e₁, …, eₙ` (successive differences, summed). -/
def stackOffset : List Int → Int
  | [] => 0
  | [_] => 0
  | e₁ :: e₂ :: rest => clockOffset e₁ e₂ + stackOffset (e₂ :: rest)

/-- List telescope: a stack's total offset depends only on its
endpoint valuations. -/
theorem stackOffset_telescope (e : Int) (rest : List Int) :
    stackOffset (e :: rest) = (rest.getLast?.getD e) - e := by
  induction rest generalizing e with
  | nil => simp [stackOffset]
  | cons f rest ih =>
      cases rest with
      | nil => simp [stackOffset, clockOffset]
      | cons g rest =>
          have ihf := ih (e := f)
          show clockOffset e f + stackOffset (f :: g :: rest) = _
          rw [ihf]
          have hlast : (f :: g :: rest).getLast? = (g :: rest).getLast? := rfl
          rw [hlast]
          cases hl : (g :: rest).getLast? with
          | none =>
              rw [List.getLast?_eq_none_iff] at hl
              simp at hl
          | some l => simp only [clockOffset, Option.getD_some]; omega

/-- No net asynchrony from pure orbit joins: any stack returning to
its starting stride valuation has total clock offset zero,
regardless of intermediate strides. -/
theorem stackOffset_cycle (e : Int) (rest : List Int)
    (h : rest.getLast? = some e) :
    stackOffset (e :: rest) = 0 := by
  rw [stackOffset_telescope, h]; simp

/-- Rank cost of a paid-anchor path: the maximum anchor rank on the
path (minimax accounting — pay the largest rank, not the sum). -/
def pathRank : List Nat → Nat
  | [] => 0
  | r :: rest => max r (pathRank rest)

/-- Appending an anchor no larger than the current path maximum does
not raise the minimax cost. -/
theorem pathRank_cons_le {r : Nat} {rest : List Nat}
    (h : r ≤ pathRank rest) :
    pathRank (r :: rest) = pathRank rest := by
  show max r (pathRank rest) = pathRank rest
  omega

/-- The minimax cost bounds every anchor rank on the path. -/
theorem le_pathRank {r : Nat} {rest : List Nat} (h : r ∈ rest) :
    r ≤ pathRank rest := by
  induction rest with
  | nil => simp at h
  | cons a t ih =>
      unfold pathRank
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

end OrbitJoin

#print axioms OrbitJoin.clockOffset_telescope3
#print axioms OrbitJoin.stackOffset_telescope
#print axioms OrbitJoin.stackOffset_cycle
#print axioms OrbitJoin.pathRank_cons_le
#print axioms OrbitJoin.le_pathRank

/-! ## Per-join arithmetic input: coefficient identity forces the offset

An affine ray `a + 2^e * s * t` (`s` odd) run through a shortcut-map
parity word of length `q` with `p` odd steps lands on
`(3^p * (a + 2^e * s * t) + c) / 2^q` for a word constant `c`
(each step divides by 2; odd steps multiply the numerator by 3).
An exact join of two such rays for every parameter `t`, written
cross-multiplied to stay in `Nat`, therefore has equal `t`
coefficients; comparing 2-adic valuations of the coefficients forces
`q₁ + e₂ = q₂ + e₁`, i.e. the clock offset `q₁ - q₂` equals the
stride-valuation difference `e₁ - e₂`. This is the per-join input
the telescope above consumes; it is exact algebra, no Collatz claim.
The parity-word landing form itself (that a concrete word gives
such `p, q, c`) is the remaining per-word check, of the same shape
as the `iterStep` ray identities in `PaidGlue.lean`. -/

namespace OrbitJoin

/-- 2-adic valuation uniqueness, core-only: an odd multiple of `2^a`
determines both `a` and the odd part. -/
theorem pow_two_mul_odd_inj {a b u v : Nat}
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, rfl⟩ := Nat.le.dest hab
    rw [Nat.pow_add, Nat.mul_assoc] at h
    have h' : u = 2 ^ d * v :=
      Nat.mul_left_cancel (Nat.pow_pos (by decide : (0 : Nat) < 2)) h
    cases d with
    | zero => simp at h'; exact ⟨rfl, h'⟩
    | succ d' =>
      rw [Nat.pow_succ] at h'
      have hpar : u % 2 = 0 := by
        rw [h']; simp [Nat.mul_assoc, Nat.mul_mod]
      omega
  | inr hba =>
    obtain ⟨d, rfl⟩ := Nat.le.dest hba
    rw [Nat.pow_add, Nat.mul_assoc] at h
    have h' : 2 ^ d * u = v :=
      Nat.mul_left_cancel (Nat.pow_pos (by decide : (0 : Nat) < 2)) h
    cases d with
    | zero => simp at h'; exact ⟨rfl, h'⟩
    | succ d' =>
      rw [Nat.pow_succ] at h'
      have hpar : v % 2 = 0 := by
        rw [← h']; simp [Nat.mul_assoc, Nat.mul_mod]
      omega

/-- Expansion of a cross-multiplied affine landing form into
coefficient-times-`t` plus constant. -/
theorem landing_expand (Q P A E S C t : Nat) :
    Q * (P * (A + E * S * t) + C) =
      (Q * (P * (E * S))) * t + Q * (P * A + C) := by
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-- Exact join of two affine rays (cross-multiplied landing forms,
equal for every parameter `t`) forces the clock/valuation balance
`q₁ + e₂ = q₂ + e₁`. Here `qᵢ` is the parity-word length (clock),
`pᵢ` its odd-step count, `eᵢ` the stride valuation, `s` the common
odd stride part, `aᵢ, cᵢ` the ray/word constants. -/
theorem join_balance {p₁ p₂ q₁ q₂ e₁ e₂ s a₁ a₂ c₁ c₂ : Nat}
    (hs : s % 2 = 1)
    (hjoin : ∀ t : Nat,
      2 ^ q₂ * (3 ^ p₁ * (a₁ + 2 ^ e₁ * s * t) + c₁) =
      2 ^ q₁ * (3 ^ p₂ * (a₂ + 2 ^ e₂ * s * t) + c₂)) :
    q₁ + e₂ = q₂ + e₁ := by
  have h0 := hjoin 0
  have h1 := hjoin 1
  rw [landing_expand, landing_expand] at h0 h1
  simp at h0 h1
  -- Equal coefficients of `t` (subtract the constant identity).
  have hcoeff :
      2 ^ q₂ * (3 ^ p₁ * (2 ^ e₁ * s)) =
      2 ^ q₁ * (3 ^ p₂ * (2 ^ e₂ * s)) := by omega
  -- Rewrite each coefficient as `2^(q+e) * (3^p * s)`, odd part last.
  have hform : ∀ (q p e : Nat),
      2 ^ q * (3 ^ p * (2 ^ e * s)) = 2 ^ (q + e) * (3 ^ p * s) := by
    intro q p e
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hform, hform] at hcoeff
  have hodd : ∀ p : Nat, (3 ^ p * s) % 2 = 1 := by
    intro p
    rw [Nat.mul_mod, Nat.pow_mod, hs]
    simp
  have := (pow_two_mul_odd_inj (hodd p₁) (hodd p₂) hcoeff).1
  omega

/-- Clock offset of an exact join equals the stride-valuation
difference: `q₁ - q₂ = e₁ - e₂`, i.e. `clockOffset e₁ e₂ = q₂ - q₁`
in the telescope's sign convention. Stacking joins telescopes by
`stackOffset_telescope`; a cyclic stack buys no net asynchrony. -/
theorem join_clock_offset {p₁ p₂ q₁ q₂ e₁ e₂ s a₁ a₂ c₁ c₂ : Nat}
    (hs : s % 2 = 1)
    (hjoin : ∀ t : Nat,
      2 ^ q₂ * (3 ^ p₁ * (a₁ + 2 ^ e₁ * s * t) + c₁) =
      2 ^ q₁ * (3 ^ p₂ * (a₂ + 2 ^ e₂ * s * t) + c₂)) :
    (q₁ : Int) - q₂ = (e₁ : Int) - e₂ ∧
    clockOffset (e₁ : Int) (e₂ : Int) = (q₂ : Int) - q₁ := by
  have h := join_balance hs hjoin
  unfold clockOffset
  constructor <;> omega

end OrbitJoin

#print axioms OrbitJoin.pow_two_mul_odd_inj
#print axioms OrbitJoin.join_balance
#print axioms OrbitJoin.join_clock_offset
