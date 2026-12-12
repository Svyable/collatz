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

What is NOT proved here: that a concrete orbit join's clock offset
equals the stride-valuation difference (that is the arithmetic
input, per join), and any Collatz statement. -/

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
          obtain ⟨l, hl⟩ : ∃ l, (g :: rest).getLast? = some l := by
            induction rest generalizing g with
            | nil => exact ⟨g, rfl⟩
            | cons a t ih =>
                obtain ⟨l, hl⟩ := ih (g := a)
                exact ⟨l, hl⟩
          rw [hl]
          simp [clockOffset]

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
