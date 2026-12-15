import CertJ21285
import CertJ24069
import CertJ29061
import CertJ6648
import CertJ60792
import CertJ47529
import CertJ50752
import CertJ78400
import CertJ3393
import CertJ8577
import CertJ31681
import CertJ32769
import CertJ33921
import CertJ54273
import CertJ65025
import CertJ75009
import CertJ83073
import CertJ93889
import CertJ101889
import CertJ109441
import CertJ2800
import CertJ23536
import CertJ26096
import CertJ26992
import CertJ58096
import CertJ92656
import CertJ106992
import CertJ120304
import CertJ217072
import CertJ220528
import CertJ26128
import CertJ67600
import CertJ155664
import CertJ233488
import CertJ261136
import CertJ288784
import CertJ344080
import CertJ399376
import CertJ21750
import CertJ57846
import CertJ218358
import CertJ261366
import CertJ310518
import CertJ35569
import CertJ208881
import CertJ383473
import CertJ421105
import CertG17587
import CertG24391

/-! # T1 assembly: `StepOn S DischargedFin` (49-case finite split)

All 49 discharged parents — 47 paid (`Paid47`) + 2 gate-free
(`GateFree2`) — carry Lean-checked certificates `Q P B` in the
`CertJ*` / `CertG*` modules (unique names, one process each at
compile time; this file imports the compiled oleans). The assembly
is the finite case split over `DischargedFin` membership.

Scope, exact: this is the mirror setting. `S` is the vendored
18,822-ray table, `Residual11` follows the StrictResidual11 pattern
(`test4 B`, with the upstream `test4 (B / 144)` identification a
landing-time check — computationally `test4 (B / 144) = false` for
all 49, see REPORT.md), and `StepOn`/`Q`/`V` are the PaidGlue mirror
definitions. No Collatz claim: `StepOn S DischargedFin` discharges
exactly these 49 parents and nothing about `R_newFin`. -/

namespace PaidCerts

/-- Landing-identification data (Lean-checked): the finite discharged
set has 49 distinct parents, 47 paid + 2 gate-free. -/
theorem dischargedFin_card :
    Collatz.StepOnGlue.Paid47.length = 47 ∧
    Collatz.StepOnGlue.GateFree2.length = 2 ∧
    (Collatz.StepOnGlue.Paid47 ++ Collatz.StepOnGlue.GateFree2).Nodup := by
  decide

/-- **T1.** `StepOn S DischargedFin`: every discharged parent `B`
(47 paid + 2 gate-free) satisfies the one-family comparison `Q P B`
for every shortcut-invariant `P`, given agreement below `B`. -/
theorem stepon_dischargedFin :
    Collatz.StepOnGlue.StepOn S Collatz.StepOnGlue.DischargedFin := by
  intro P hp B _hB _hS hD below
  unfold Collatz.StepOnGlue.DischargedFin
    Collatz.StepOnGlue.Paid47 Collatz.StepOnGlue.GateFree2 at hD
  rcases hD with hD | hD
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaidCerts.q_paid_j21285 hp below
    · exact PaidCerts.q_paid_j24069 hp below
    · exact PaidCerts.q_paid_j29061 hp below
    · exact PaidCerts.q_paid_j6648 hp below
    · exact PaidCerts.q_paid_j60792 hp below
    · exact PaidCerts.q_paid_j47529 hp below
    · exact PaidCerts.q_paid_j50752 hp below
    · exact PaidCerts.q_paid_j78400 hp below
    · exact PaidCerts.q_paid_j3393 hp below
    · exact PaidCerts.q_paid_j8577 hp below
    · exact PaidCerts.q_paid_j31681 hp below
    · exact PaidCerts.q_paid_j32769 hp below
    · exact PaidCerts.q_paid_j33921 hp below
    · exact PaidCerts.q_paid_j54273 hp below
    · exact PaidCerts.q_paid_j65025 hp below
    · exact PaidCerts.q_paid_j75009 hp below
    · exact PaidCerts.q_paid_j83073 hp below
    · exact PaidCerts.q_paid_j93889 hp below
    · exact PaidCerts.q_paid_j101889 hp below
    · exact PaidCerts.q_paid_j109441 hp below
    · exact PaidCerts.q_paid_j2800 hp below
    · exact PaidCerts.q_paid_j23536 hp below
    · exact PaidCerts.q_paid_j26096 hp below
    · exact PaidCerts.q_paid_j26992 hp below
    · exact PaidCerts.q_paid_j58096 hp below
    · exact PaidCerts.q_paid_j92656 hp below
    · exact PaidCerts.q_paid_j106992 hp below
    · exact PaidCerts.q_paid_j120304 hp below
    · exact PaidCerts.q_paid_j217072 hp below
    · exact PaidCerts.q_paid_j220528 hp below
    · exact PaidCerts.q_paid_j26128 hp below
    · exact PaidCerts.q_paid_j67600 hp below
    · exact PaidCerts.q_paid_j155664 hp below
    · exact PaidCerts.q_paid_j233488 hp below
    · exact PaidCerts.q_paid_j261136 hp below
    · exact PaidCerts.q_paid_j288784 hp below
    · exact PaidCerts.q_paid_j344080 hp below
    · exact PaidCerts.q_paid_j399376 hp below
    · exact PaidCerts.q_paid_j21750 hp below
    · exact PaidCerts.q_paid_j57846 hp below
    · exact PaidCerts.q_paid_j218358 hp below
    · exact PaidCerts.q_paid_j261366 hp below
    · exact PaidCerts.q_paid_j310518 hp below
    · exact PaidCerts.q_paid_j35569 hp below
    · exact PaidCerts.q_paid_j208881 hp below
    · exact PaidCerts.q_paid_j383473 hp below
    · exact PaidCerts.q_paid_j421105 hp below
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · exact PaidCerts.q_gatefree_g17587 hp below
    · exact PaidCerts.q_gatefree_g24391 hp below

end PaidCerts

#print axioms PaidCerts.dischargedFin_card
#print axioms PaidCerts.stepon_dischargedFin
