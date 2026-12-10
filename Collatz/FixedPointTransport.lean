import Collatz.Scaleup.P1

/-!
# Fixed-point transport: a variable-clock coalescence certificate

Research candidate, 2026-12-10. The two shifted coordinates x+1 and x-1
linearize different blocks. The result joins these blocks using the exact
P1 engine adapter. All divisibility and size obligations are explicit.
No assertion of universal coverage, novelty, or Collatz termination.
Kernel/axiom validation is required before treating this port as certified.
-/

namespace Collatz.FixedPointTransport

open Collatz.Scaleup.P1

/-- A climb need not be maximal: the terminal multiplier may itself be even. -/
theorem partial_climb (k v : Nat) (hv : 0 < v) :
    iter collatzT k (2 ^ k * v - 1) = 3 ^ k * v - 1 := by
  induction k generalizing v with
  | zero => simp [iter]
  | succ k ih =>
    have hx : 0 < 2 ^ k * v := Nat.mul_pos (two_pow_pos k) hv
    have hpow : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by
      rw [pow_succ_eq]
      ring
    have hstep : collatzT (2 * (2 ^ k * v) - 1) =
        2 ^ k * (3 * v) - 1 := by
      rw [collatzT_of_odd (by omega)]
      rw [show 2 ^ k * (3 * v) = 3 * (2 ^ k * v) by ring]
      omega
    calc
      iter collatzT (k + 1) (2 ^ (k + 1) * v - 1) =
          iter collatzT k (collatzT (2 * (2 ^ k * v) - 1)) := by
            rw [iter_succ', hpow]
      _ = iter collatzT k (2 ^ k * (3 * v) - 1) := by rw [hstep]
      _ = 3 ^ k * (3 * v) - 1 := ih (3 * v) (by omega)
      _ = 3 ^ (k + 1) * v - 1 := by
        rw [pow_succ_eq]
        congr 1
        ring

/-- Transport around +1: an inverse I_2 block is replayed forward.
Unlike a maximal chain statement, this holds for every h and u. -/
theorem anchor_transport (h u : Nat) :
    iter collatzT (2 * h) (1 + 4 ^ (h + 1) * u) =
      1 + 4 * (3 ^ h * u) := by
  induction h generalizing u with
  | zero => simp [iter]; omega
  | succ h ih =>
    have hp : 4 ^ (h + 1 + 1) * u = 16 * (4 ^ h * u) := by
      rw [show h + 1 + 1 = h + 2 by omega, pow_add]
      norm_num <;> ring
    have hblock : iter collatzT 2 (1 + 4 ^ (h + 1 + 1) * u) =
        1 + 4 ^ (h + 1) * (3 * u) := by
      rw [hp, two_step_of_eight_dvd (show 8 ∣ 16 * (4 ^ h * u) from
        ⟨2 * (4 ^ h * u), by ring⟩)]
      rw [pow_succ_eq]
      have he : 4 * 4 ^ h * (3 * u) = 12 * (4 ^ h * u) := by ring
      rw [he]
      omega
    calc
      iter collatzT (2 * (h + 1)) (1 + 4 ^ (h + 1 + 1) * u) =
          iter collatzT (2 * h)
            (iter collatzT 2 (1 + 4 ^ (h + 1 + 1) * u)) := by
              rw [show 2 * (h + 1) = 2 * h + 2 by omega, iter_add]
      _ = iter collatzT (2 * h) (1 + 4 ^ (h + 1) * (3 * u)) := by rw [hblock]
      _ = 1 + 4 * (3 ^ h * (3 * u)) := ih (3 * u)
      _ = 1 + 4 * (3 ^ (h + 1) * u) := by rw [pow_succ_eq]; ring

/-- A transport certificate is a witness to exact integrality and strict
rank payment. No assertion that such witnesses exist for all inputs. -/
def TransportCertificate (h k u v : Nat) : Prop :=
  0 < k ∧ 0 < v ∧ (3 ^ h * u) % 2 = 1 ∧
  3 ^ k * v = 4 ^ (h + 1) * u + 2 ∧
  2 ^ k * v < 3 ^ h * u + 1

/-- Bridge the -1 and +1 affine charts, then use the existing odd meeting. -/
theorem transport_meeting (h k u v : Nat)
    (hv : 0 < v) (ho : (3 ^ h * u) % 2 = 1)
    (he : 3 ^ k * v = 4 ^ (h + 1) * u + 2) :
    collatzStep^[k + 2 * h + 3] (2 ^ k * v - 1) =
      collatzStep (3 ^ h * u) := by
  rw [← iter_eq_engine, ← step_eq_engine]
  rw [show k + 2 * h + 3 = 3 + (2 * h + k) by omega,
    iter_add, iter_add, partial_climb k v hv, he]
  rw [show 4 ^ (h + 1) * u + 2 - 1 = 1 + 4 ^ (h + 1) * u by omega,
    anchor_transport]
  rw [show 1 + 4 * (3 ^ h * u) = 4 * (3 ^ h * u) + 1 by omega]
  exact meeting_of_four_mul_add_one ho

/-- Convert the certificate to a smaller positive coalescing representative
for the canonical engine. The rank comparison is strict. -/
theorem transport_reduces (h k u v : Nat) (hc : TransportCertificate h k u v) :
    ∃ m : Nat, 0 < m ∧ m < 3 ^ h * u ∧
      collatzStep^[k + 2 * h + 3] m = collatzStep (3 ^ h * u) := by
  rcases hc with ⟨hk, hv, ho, he, hlt⟩
  refine ⟨2 ^ k * v - 1, ?_, by omega, transport_meeting h k u v hv ho he⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ_eq]
  have hp : 0 < 2 ^ j * v := Nat.mul_pos (two_pow_pos j) hv
  rw [show 2 * 2 ^ j * v = 2 * (2 ^ j * v) by ring]
  omega

/-- An exact integer-only slope test, avoiding real logarithms and rounding.
The second inequality ensures the intercept cannot undo contraction. -/
theorem slope_pays (h k u v : Nat) (hu : 0 < u)
    (he : 3 ^ k * v = 4 ^ (h + 1) * u + 2)
    (hs : 2 ^ k * 4 ^ (h + 1) < 3 ^ k * 3 ^ h)
    (hi : 2 * 2 ^ k ≤ 3 ^ k) :
    2 ^ k * v < 3 ^ h * u + 1 := by
  have hs' := Nat.mul_lt_mul_of_pos_right hs hu
  have he' : 3 ^ k * (2 ^ k * v) =
      (2 ^ k * 4 ^ (h + 1)) * u + 2 * 2 ^ k := by
    calc
      _ = 2 ^ k * (3 ^ k * v) := by ring
      _ = _ := by rw [he]; ring
  by_contra hn
  have hb : 3 ^ h * u + 1 ≤ 2 ^ k * v := by omega
  have hb' := Nat.mul_le_mul_left (3 ^ k) hb
  have hr : 3 ^ k * (3 ^ h * u + 1) =
      (3 ^ k * 3 ^ h) * u + 3 ^ k := by ring
  rw [hr, he'] at hb'
  omega

/-- Explicit replay of a nontrivial debt-one witness. -/
theorem debt_one_certificate : TransportCertificate 1 5 91 6 := by
  unfold TransportCertificate
  decide

theorem debt_one_meeting : collatzStep^[10] 191 = collatzStep 273 := by decide

#print axioms partial_climb
#print axioms anchor_transport
#print axioms transport_meeting
#print axioms transport_reduces
#print axioms slope_pays
#print axioms debt_one_certificate
#print axioms debt_one_meeting

end Collatz.FixedPointTransport
