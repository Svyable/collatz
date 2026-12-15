import Collatz.PaidConnectivity

/-! Exact depth-48 two-arm witnesses for five pinned search cases.
The constructive rank adapter leaves sparse admission as a hypothesis:
the upstream sparse ledger is not imported by this module. -/

namespace Collatz.FivePaidWitnesses

open Collatz.PaidConnectivity

def profile (n : ℕ) : Prop := n % 144 = 10

def rankOf (S : ℕ → Prop) [DecidablePred S] (n : ℕ) : ℕ :=
  if S n then n else 1769481 * n

theorem self_le_rankOf {S : ℕ → Prop} [DecidablePred S] (n : ℕ) :
    n ≤ rankOf S n := by
  unfold rankOf
  split <;> omega

structure Row (b c : ℕ) where
  anchorPos : 0 < c
  anchorProfile : profile c
  anchorLt : c < b
  left : ∃ i j, collatzStep^[i] b = collatzStep^[j] c
  right : ∃ i j, collatzStep^[i] (9 * b - 1) = collatzStep^[j] (9 * c - 1)

private theorem iterPath {paid : ℕ → ℕ → Prop} (n x : ℕ) :
    Reach collatzStep paid x (collatzStep^[n] x) := by
  induction n generalizing x with
  | zero => exact Reach.refl x
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact Reach.trans (Reach.orbit x) (ih (collatzStep x))

private theorem meetPath {paid : ℕ → ℕ → Prop} {x y : ℕ}
    (h : ∃ i j, collatzStep^[i] x = collatzStep^[j] y) :
    Reach collatzStep paid x y := by
  obtain ⟨i, j, h⟩ := h
  have h₁ := iterPath (paid := paid) i x
  have h₂ := iterPath (paid := paid) j y
  rw [h] at h₁
  exact Reach.trans h₁ (Reach.symm h₂)

theorem Row.toPaidPath {b c : ℕ} {S : ℕ → Prop} [DecidablePred S]
    (row : Row b c) (hc : S c) :
    Reach collatzStep (Paid profile (rankOf S) b) b (9 * b - 1) := by
  have hpay : Paid profile (rankOf S) b c (9 * c - 1) := by
    refine ⟨row.anchorPos, row.anchorProfile, ?_, rfl⟩
    have hr := self_le_rankOf (S := S) b
    have hrc : rankOf S c = c := by
      unfold rankOf
      split <;> simp_all
    rw [hrc]
    exact row.anchorLt.trans_le hr
  exact Reach.trans (meetPath row.left)
    (Reach.trans (Reach.gate hpay) (Reach.symm (meetPath row.right)))

set_option maxRecDepth 10000

theorem row1 : Row 66026602 386794 := by
  refine ⟨by decide, by unfold profile; decide, by decide, ⟨27, 18, ?_⟩, ⟨40, 31, ?_⟩⟩
  · exact (show collatzStep^[27] 66026602 = 9683 by decide).trans
      (show collatzStep^[18] 386794 = 9683 by decide).symm
  · exact (show collatzStep^[40] (9 * 66026602 - 1) = 2585 by decide).trans
      (show collatzStep^[31] (9 * 386794 - 1) = 2585 by decide).symm

/-- Concrete surviving request-source trace (external ray index 128). Its linkage
to the upstream request table is not asserted here. -/
theorem source1 : ∀ i : Fin 18, 101871 ≤ collatzStep^[i.val] 101871 := by
  decide

theorem row2 : Row 82394218 362026 := by
  refine ⟨by decide, by unfold profile; decide, by decide, ⟨35, 24, ?_⟩, ⟨48, 37, ?_⟩⟩
  · exact (show collatzStep^[35] 82394218 = 3827 by decide).trans
      (show collatzStep^[24] 362026 = 3827 by decide).symm
  · exact (show collatzStep^[48] (9 * 82394218 - 1) = 3062 by decide).trans
      (show collatzStep^[37] (9 * 362026 - 1) = 3062 by decide).symm

/-- Concrete surviving request-source trace (external ray index 0). Its linkage
to the upstream request table is not asserted here. -/
theorem source2 : ∀ i : Fin 22, 1448103 ≤ collatzStep^[i.val] 1448103 := by
  decide

theorem row3 : Row 93453418 11386 := by
  refine ⟨by decide, by unfold profile; decide, by decide, ⟨43, 38, ?_⟩, ⟨48, 35, ?_⟩⟩
  · exact (show collatzStep^[43] 93453418 = 17 by decide).trans
      (show collatzStep^[38] 11386 = 17 by decide).symm
  · exact (show collatzStep^[48] (9 * 93453418 - 1) = 386 by decide).trans
      (show collatzStep^[35] (9 * 11386 - 1) = 386 by decide).symm

/-- Concrete surviving request-source trace (external ray index 0). Its linkage
to the upstream request table is not asserted here. -/
theorem source3 : ∀ i : Fin 17, 45543 ≤ collatzStep^[i.val] 45543 := by
  decide

theorem row4 : Row 98503786 170938 := by
  refine ⟨by decide, by unfold profile; decide, by decide, ⟨33, 27, ?_⟩, ⟨45, 39, ?_⟩⟩
  · exact (show collatzStep^[33] 98503786 = 6095 by decide).trans
      (show collatzStep^[27] 170938 = 6095 by decide).symm
  · exact (show collatzStep^[45] (9 * 98503786 - 1) = 362 by decide).trans
      (show collatzStep^[39] (9 * 170938 - 1) = 362 by decide).symm

/-- Concrete surviving request-source trace (external ray index 0). Its linkage
to the upstream request table is not asserted here. -/
theorem source4 : ∀ i : Fin 21, 683751 ≤ collatzStep^[i.val] 683751 := by
  decide

theorem row5 : Row 36526186 285274 := by
  refine ⟨by decide, by unfold profile; decide, by decide, ⟨43, 33, ?_⟩, ⟨45, 38, ?_⟩⟩
  · exact (show collatzStep^[43] 36526186 = 20 by decide).trans
      (show collatzStep^[33] 285274 = 20 by decide).symm
  · exact (show collatzStep^[45] (9 * 36526186 - 1) = 3620 by decide).trans
      (show collatzStep^[38] (9 * 285274 - 1) = 3620 by decide).symm

/-- Concrete surviving request-source trace (external ray index 0). Its linkage
to the upstream request table is not asserted here. -/
theorem source5 : ∀ i : Fin 22, 1141095 ≤ collatzStep^[i.val] 1141095 := by
  decide

#print axioms self_le_rankOf
#print axioms Row.toPaidPath
#print axioms row1
#print axioms source1
#print axioms row2
#print axioms source2
#print axioms row3
#print axioms source3
#print axioms row4
#print axioms source4
#print axioms row5
#print axioms source5

end Collatz.FivePaidWitnesses
