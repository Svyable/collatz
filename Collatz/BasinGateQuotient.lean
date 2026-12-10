import Collatz.BasinFloor
import Collatz.PaidConnectivity
import Collatz.OrbitGateQuotient

/-! Bridge the certified basin-floor invariant to the rank-paid comparison
graph. This is an exact reformulation, not an algorithm computing floors
and not a proof of any remaining Principia residual. -/
namespace Collatz.BasinGateQuotient

open Collatz.OrbitGateQuotient

/-- The paid graph is exactly the graph on orbit minima with one projected
edge for each actual paid comparison. No ordinary iteration edges remain. -/
theorem reach_iff_floor_path (step : ℕ → ℕ) (paid : ℕ → ℕ → Prop) (x y : ℕ) :
    PaidConnectivity.Reach step paid x y ↔
      Path (Project (BasinFloor.floor step) paid)
        (BasinFloor.floor step x) (BasinFloor.floor step y) := by
  rw [PaidConnectivity.iff_all_labels]
  exact iff_projected_path step (BasinFloor.floor step) paid
    (fun n => (BasinFloor.floor_step step n).symm)
    (fun P hp n => BasinFloor.meet_label hp (BasinFloor.floor_meet step n)) x y

/-- The exact comparison at an original wallet B can be discharged iff
its two orbit minima are connected by the original wallet's paid edges. -/
theorem rank_comparison_iff_floor_path
    (admitted : ℕ → Prop) (rank : ℕ → ℕ) (B : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (collatzStep n)) →
      (∀ c, 0 < c → admitted c → rank c < rank B → (P c ↔ P (9*c-1))) →
      (P B ↔ P (9*B-1))) ↔
      Path (Project (BasinFloor.floor collatzStep)
        (PaidConnectivity.Paid admitted rank B))
        (BasinFloor.floor collatzStep B) (BasinFloor.floor collatzStep (9*B-1)) :=
  (PaidConnectivity.iff_rank_comparison admitted rank B).symm.trans
    (reach_iff_floor_path collatzStep (PaidConnectivity.Paid admitted rank B) B (9*B-1))

/-- If direct coalescence fails, every successful proof from the original
rank wallet requires a genuine paid gate crossing the source orbit basin. -/
theorem rank_gate_crossing
    (admitted : ℕ → Prop) (rank : ℕ → ℕ) (B : ℕ)
    (h : PaidConnectivity.Reach collatzStep (PaidConnectivity.Paid admitted rank B)
      B (9*B-1))
    (hne : ¬ BasinFloor.Meet collatzStep B (9*B-1)) :
    ∃ c, 0 < c ∧ admitted c ∧ rank c < rank B ∧
      ((BasinFloor.Meet collatzStep B c ∧ ¬ BasinFloor.Meet collatzStep B (9*c-1)) ∨
       (BasinFloor.Meet collatzStep B (9*c-1) ∧ ¬ BasinFloor.Meet collatzStep B c)) := by
  have path := (reach_iff_floor_path collatzStep
    (PaidConnectivity.Paid admitted rank B) B (9*B-1)).mp h
  have ne : BasinFloor.floor collatzStep B ≠ BasinFloor.floor collatzStep (9*B-1) :=
    fun e => hne ((BasinFloor.floor_eq_iff_meet _ _ _).mp e)
  obtain ⟨c, d, hc, cross⟩ := original_crossing path ne
  obtain ⟨pos, adm, lt, rfl⟩ := hc
  refine ⟨c, pos, adm, lt, ?_⟩
  rcases cross with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨(BasinFloor.floor_eq_iff_meet _ _ _).mp ha.symm,
      fun hm => hb ((BasinFloor.floor_eq_iff_meet _ _ _).mpr hm).symm⟩
  · exact Or.inr ⟨(BasinFloor.floor_eq_iff_meet _ _ _).mp ha.symm,
      fun hm => hb ((BasinFloor.floor_eq_iff_meet _ _ _).mpr hm).symm⟩

#print axioms reach_iff_floor_path
#print axioms rank_comparison_iff_floor_path
#print axioms rank_gate_crossing

end Collatz.BasinGateQuotient
