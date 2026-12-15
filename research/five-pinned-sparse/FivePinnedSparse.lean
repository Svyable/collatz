import Collatz.Community.Ledger.OneFamilyStepBridge

/-!
# Five finite paid comparisons in the pinned Principia induction

This module runs against the pinned upstream Lean and Mathlib, not this
repository's default toolchain. The packed request rows are checked using
kernel reduction; only the five specified parents are covered.
-/

namespace CollatzConjecture.DotFiveSparse

open TriplingOneFamilySparseRequests

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private def row0 : RequestRay := ⟨615, 576, 154, 144⟩
private def row128 : RequestRay := ⟨101871, 82944, 386794, 314928⟩

private theorem row0_checked :
    TriplingMersenneSupport.paperRequests[0]? = some row0 := rfl

private theorem row128_checked :
    TriplingMersenneSupport.paperRequests[128]? = some row128 := rfl

private theorem fromRay {r : RequestRay} {t c : ℕ}
    (mem : r ∈ TriplingMersenneSupport.paperRequests)
    (stride : 0 < r.parentStride) (pc : parent r t = c) (profile : c % 144 = 10)
    (survives : drops (source r t) (Nat.size (source r t)) (source r t) = false) :
    TriplingMersenneSupport.S c := by
  unfold TriplingMersenneSupport.S
  rw [← pc]
  exact sparse_of_request mem stride (pc ▸ profile) survives

private theorem row0_live {t c : ℕ}
    (pc : parent row0 t = c) (profile : c % 144 = 10)
    (survives : drops (source row0 t) (Nat.size (source row0 t)) (source row0 t) = false) :
    TriplingMersenneSupport.S c :=
  fromRay (List.mem_of_getElem? row0_checked) (by decide) pc profile survives

private theorem step_at {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b c il jl ml ir jr mr : ℕ}
    (hb : TriplingMersenneSupport.S b) (hc : TriplingMersenneSupport.S c)
    (lt : c < b) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b)
    (leftB : (shortcutStep^[il]) b = ml)
    (leftC : (shortcutStep^[jl]) c = ml)
    (rightB : (shortcutStep^[ir]) (9*b-1) = mr)
    (rightC : (shortcutStep^[jr]) (9*c-1) = mr) :
    Q P b := by
  have hlb := OneFamilyChainEndToEnd.label_iterate hp il b
  have hlc := OneFamilyChainEndToEnd.label_iterate hp jl c
  have hrb := OneFamilyChainEndToEnd.label_iterate hp ir (9*b-1)
  have hrc := OneFamilyChainEndToEnd.label_iterate hp jr (9*c-1)
  rw [leftB] at hlb
  rw [leftC] at hlc
  rw [rightB] at hrb
  rw [rightC] at hrc
  exact hlb.trans (hlc.symm.trans
    ((OneFamilyStepBridge.q_of_sparse_below hb hc lt below).trans (hrc.trans hrb.symm)))

theorem anchor1_sparse : TriplingMersenneSupport.S 386794 :=
  fromRay (r := row128) (t := 0) (List.mem_of_getElem? row128_checked) (by decide) (by decide)
    (by decide) (by decide)

theorem anchor2_sparse : TriplingMersenneSupport.S 362026 :=
  row0_live (t := 2513) (by decide) (by decide) (by decide)

theorem anchor3_sparse : TriplingMersenneSupport.S 11386 :=
  row0_live (t := 78) (by decide) (by decide) (by decide)

theorem anchor4_sparse : TriplingMersenneSupport.S 170938 :=
  row0_live (t := 1186) (by decide) (by decide) (by decide)

theorem anchor5_sparse : TriplingMersenneSupport.S 285274 :=
  row0_live (t := 1980) (by decide) (by decide) (by decide)

/-- Only the original five physical parents, not their surrounding rays. -/
def Covered (b : ℕ) : Prop :=
  b = 66026602 ∨
  b = 82394218 ∨
  b = 93453418 ∨
  b = 98503786 ∨
  b = 36526186

theorem stepOnCovered : OneFamilyResidual.StepOn Covered := by
  intro P hp b _ hb hCov below
  unfold Covered at hCov
  rcases hCov with h | h | h | h | h
  · subst b
    exact step_at hp (il := 27) (jl := 18) (ml := 9683) (ir := 40) (jr := 31) (mr := 2585)
      hb anchor1_sparse (by decide) below (by decide) (by decide) (by decide) (by decide)
  · subst b
    exact step_at hp (il := 35) (jl := 24) (ml := 3827) (ir := 48) (jr := 37) (mr := 3062)
      hb anchor2_sparse (by decide) below (by decide) (by decide) (by decide) (by decide)
  · subst b
    exact step_at hp (il := 43) (jl := 38) (ml := 17) (ir := 48) (jr := 35) (mr := 386)
      hb anchor3_sparse (by decide) below (by decide) (by decide) (by decide) (by decide)
  · subst b
    exact step_at hp (il := 33) (jl := 27) (ml := 6095) (ir := 45) (jr := 39) (mr := 362)
      hb anchor4_sparse (by decide) below (by decide) (by decide) (by decide) (by decide)
  · subst b
    exact step_at hp (il := 43) (jl := 33) (ml := 20) (ir := 45) (jr := 38) (mr := 3620)
      hb anchor5_sparse (by decide) below (by decide) (by decide) (by decide) (by decide)

theorem collatz_iff_without_five :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (fun b => OneFamilyStepBridge.Residual11 b ∧ ¬ Covered b) := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp b pb hb hout below
  by_cases hC : Covered b
  · exact stepOnCovered P hp b pb hb hC below
  · have hnR : ¬ OneFamilyStepBridge.Residual11 b := fun hR => hout ⟨hR, hC⟩
    exact OneFamilyStepBridge.off_residual11 P hp b pb hb hnR below

#print axioms row0_checked
#print axioms row128_checked
#print axioms anchor1_sparse
#print axioms anchor2_sparse
#print axioms anchor3_sparse
#print axioms anchor4_sparse
#print axioms anchor5_sparse
#print axioms stepOnCovered
#print axioms collatz_iff_without_five

end CollatzConjecture.DotFiveSparse
