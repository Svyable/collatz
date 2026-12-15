import T1Assembly
import Landing
import Recursion

/-! # Assembly: T1 + landing checks + `R_newFin` recursion

LEAN-CHECKED (imports the merged T1 packet #87, so this file is
only as strong as that packet plus `Landing.lean`/`Recursion.lean`):
* every discharged parent is in `S`, positive, and in mirror
  `Residual11` (per-certificate facts, 49-case split);
* hence mirror `Residual11` decomposes pointwise as
  `DischargedFin ∨ R_newFin`, exclusively;
* hence, with T1, `StepOn S Residual11 ↔ StepOn S (R_newFin
  Residual11)` in the mirror setting: the residual obligation is
  exactly `R_newFin`. It is not discharged here. No Collatz claim.
-/

namespace LandingRecursion

open Collatz.StepOnGlue

/-- Discharged parents sit inside mirror `Residual11`. -/
theorem dischargedFin_subset_residual11 {B : ℕ}
    (hD : DischargedFin B) : PaidCerts.Residual11 B := by
  unfold DischargedFin Paid47 GateFree2 at hD
  rcases hD with hD | hD
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaidCerts.residual11_j21285
    · exact PaidCerts.residual11_j24069
    · exact PaidCerts.residual11_j29061
    · exact PaidCerts.residual11_j6648
    · exact PaidCerts.residual11_j60792
    · exact PaidCerts.residual11_j47529
    · exact PaidCerts.residual11_j50752
    · exact PaidCerts.residual11_j78400
    · exact PaidCerts.residual11_j3393
    · exact PaidCerts.residual11_j8577
    · exact PaidCerts.residual11_j31681
    · exact PaidCerts.residual11_j32769
    · exact PaidCerts.residual11_j33921
    · exact PaidCerts.residual11_j54273
    · exact PaidCerts.residual11_j65025
    · exact PaidCerts.residual11_j75009
    · exact PaidCerts.residual11_j83073
    · exact PaidCerts.residual11_j93889
    · exact PaidCerts.residual11_j101889
    · exact PaidCerts.residual11_j109441
    · exact PaidCerts.residual11_j2800
    · exact PaidCerts.residual11_j23536
    · exact PaidCerts.residual11_j26096
    · exact PaidCerts.residual11_j26992
    · exact PaidCerts.residual11_j58096
    · exact PaidCerts.residual11_j92656
    · exact PaidCerts.residual11_j106992
    · exact PaidCerts.residual11_j120304
    · exact PaidCerts.residual11_j217072
    · exact PaidCerts.residual11_j220528
    · exact PaidCerts.residual11_j26128
    · exact PaidCerts.residual11_j67600
    · exact PaidCerts.residual11_j155664
    · exact PaidCerts.residual11_j233488
    · exact PaidCerts.residual11_j261136
    · exact PaidCerts.residual11_j288784
    · exact PaidCerts.residual11_j344080
    · exact PaidCerts.residual11_j399376
    · exact PaidCerts.residual11_j21750
    · exact PaidCerts.residual11_j57846
    · exact PaidCerts.residual11_j218358
    · exact PaidCerts.residual11_j261366
    · exact PaidCerts.residual11_j310518
    · exact PaidCerts.residual11_j35569
    · exact PaidCerts.residual11_j208881
    · exact PaidCerts.residual11_j383473
    · exact PaidCerts.residual11_j421105
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · exact PaidCerts.residual11_g17587
    · exact PaidCerts.residual11_g24391

/-- Discharged parents are sparse (`S`) and positive. -/
theorem dischargedFin_S_pos {B : ℕ}
    (hD : DischargedFin B) : PaidCerts.S B ∧ 0 < B := by
  unfold DischargedFin Paid47 GateFree2 at hD
  rcases hD with hD | hD
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨PaidCerts.inS_B_j21285, by decide⟩
    · exact ⟨PaidCerts.inS_B_j24069, by decide⟩
    · exact ⟨PaidCerts.inS_B_j29061, by decide⟩
    · exact ⟨PaidCerts.inS_B_j6648, by decide⟩
    · exact ⟨PaidCerts.inS_B_j60792, by decide⟩
    · exact ⟨PaidCerts.inS_B_j47529, by decide⟩
    · exact ⟨PaidCerts.inS_B_j50752, by decide⟩
    · exact ⟨PaidCerts.inS_B_j78400, by decide⟩
    · exact ⟨PaidCerts.inS_B_j3393, by decide⟩
    · exact ⟨PaidCerts.inS_B_j8577, by decide⟩
    · exact ⟨PaidCerts.inS_B_j31681, by decide⟩
    · exact ⟨PaidCerts.inS_B_j32769, by decide⟩
    · exact ⟨PaidCerts.inS_B_j33921, by decide⟩
    · exact ⟨PaidCerts.inS_B_j54273, by decide⟩
    · exact ⟨PaidCerts.inS_B_j65025, by decide⟩
    · exact ⟨PaidCerts.inS_B_j75009, by decide⟩
    · exact ⟨PaidCerts.inS_B_j83073, by decide⟩
    · exact ⟨PaidCerts.inS_B_j93889, by decide⟩
    · exact ⟨PaidCerts.inS_B_j101889, by decide⟩
    · exact ⟨PaidCerts.inS_B_j109441, by decide⟩
    · exact ⟨PaidCerts.inS_B_j2800, by decide⟩
    · exact ⟨PaidCerts.inS_B_j23536, by decide⟩
    · exact ⟨PaidCerts.inS_B_j26096, by decide⟩
    · exact ⟨PaidCerts.inS_B_j26992, by decide⟩
    · exact ⟨PaidCerts.inS_B_j58096, by decide⟩
    · exact ⟨PaidCerts.inS_B_j92656, by decide⟩
    · exact ⟨PaidCerts.inS_B_j106992, by decide⟩
    · exact ⟨PaidCerts.inS_B_j120304, by decide⟩
    · exact ⟨PaidCerts.inS_B_j217072, by decide⟩
    · exact ⟨PaidCerts.inS_B_j220528, by decide⟩
    · exact ⟨PaidCerts.inS_B_j26128, by decide⟩
    · exact ⟨PaidCerts.inS_B_j67600, by decide⟩
    · exact ⟨PaidCerts.inS_B_j155664, by decide⟩
    · exact ⟨PaidCerts.inS_B_j233488, by decide⟩
    · exact ⟨PaidCerts.inS_B_j261136, by decide⟩
    · exact ⟨PaidCerts.inS_B_j288784, by decide⟩
    · exact ⟨PaidCerts.inS_B_j344080, by decide⟩
    · exact ⟨PaidCerts.inS_B_j399376, by decide⟩
    · exact ⟨PaidCerts.inS_B_j21750, by decide⟩
    · exact ⟨PaidCerts.inS_B_j57846, by decide⟩
    · exact ⟨PaidCerts.inS_B_j218358, by decide⟩
    · exact ⟨PaidCerts.inS_B_j261366, by decide⟩
    · exact ⟨PaidCerts.inS_B_j310518, by decide⟩
    · exact ⟨PaidCerts.inS_B_j35569, by decide⟩
    · exact ⟨PaidCerts.inS_B_j208881, by decide⟩
    · exact ⟨PaidCerts.inS_B_j383473, by decide⟩
    · exact ⟨PaidCerts.inS_B_j421105, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · exact ⟨PaidCerts.inS_B_g17587, by decide⟩
    · exact ⟨PaidCerts.inS_B_g24391, by decide⟩

/-- Pointwise decomposition of mirror `Residual11`: discharged
(49 parents) or in `R_newFin`, exclusively. -/
theorem residual11_eq_dischargedFin_or_r_newFin (B : ℕ) :
    PaidCerts.Residual11 B ↔
      DischargedFin B ∨ R_newFin PaidCerts.Residual11 B :=
  residual_eq_discharged_or_peel
    (fun _ hD => dischargedFin_subset_residual11 hD) B

/-- **The recursion, instantiated.** With T1 (#87), the mirror
residual obligation is exactly `StepOn S (R_newFin Residual11)`.
Open side: the right-hand side. -/
theorem stepOn_residual11_iff_r_newFin_mirror :
    StepOn PaidCerts.S PaidCerts.Residual11 ↔
      StepOn PaidCerts.S (R_newFin PaidCerts.Residual11) :=
  stepOn_residual11_iff_r_newFin PaidCerts.stepon_dischargedFin

end LandingRecursion

#print axioms LandingRecursion.dischargedFin_subset_residual11
#print axioms LandingRecursion.stepOn_residual11_iff_r_newFin_mirror
