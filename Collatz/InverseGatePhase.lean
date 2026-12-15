import Lean

/-! The 18 dyadic phases of the normalized profile gate.
All arithmetic in this module is independent of the Collatz conjecture. -/
namespace Collatz.InverseGatePhase

/-- Every nonmultiple of three reaches the normalized lower-arm residue
under one of the first eighteen pure dyadic lifts. -/
theorem phase_exists (n : Nat) (hn : n % 3 ≠ 0) :
    ∃ d : Nat, d ≤ 17 ∧ (2^d * n) % 27 = 2 := by
  have h : n % 27 = 1 ∨ n % 27 = 2 ∨ n % 27 = 4 ∨ n % 27 = 5 ∨ n % 27 = 7 ∨ n % 27 = 8 ∨ n % 27 = 10 ∨ n % 27 = 11 ∨ n % 27 = 13 ∨ n % 27 = 14 ∨ n % 27 = 16 ∨ n % 27 = 17 ∨ n % 27 = 19 ∨ n % 27 = 20 ∨ n % 27 = 22 ∨ n % 27 = 23 ∨ n % 27 = 25 ∨ n % 27 = 26 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨1, by decide, ?_⟩
    change (2 * n) % 27 = 2
    omega
  · refine ⟨0, by decide, ?_⟩
    change (1 * n) % 27 = 2
    omega
  · refine ⟨17, by decide, ?_⟩
    change (131072 * n) % 27 = 2
    omega
  · refine ⟨14, by decide, ?_⟩
    change (16384 * n) % 27 = 2
    omega
  · refine ⟨3, by decide, ?_⟩
    change (8 * n) % 27 = 2
    omega
  · refine ⟨16, by decide, ?_⟩
    change (65536 * n) % 27 = 2
    omega
  · refine ⟨13, by decide, ?_⟩
    change (8192 * n) % 27 = 2
    omega
  · refine ⟨6, by decide, ?_⟩
    change (64 * n) % 27 = 2
    omega
  · refine ⟨11, by decide, ?_⟩
    change (2048 * n) % 27 = 2
    omega
  · refine ⟨2, by decide, ?_⟩
    change (4 * n) % 27 = 2
    omega
  · refine ⟨15, by decide, ?_⟩
    change (32768 * n) % 27 = 2
    omega
  · refine ⟨4, by decide, ?_⟩
    change (16 * n) % 27 = 2
    omega
  · refine ⟨7, by decide, ?_⟩
    change (128 * n) % 27 = 2
    omega
  · refine ⟨12, by decide, ?_⟩
    change (4096 * n) % 27 = 2
    omega
  · refine ⟨5, by decide, ?_⟩
    change (32 * n) % 27 = 2
    omega
  · refine ⟨8, by decide, ?_⟩
    change (256 * n) % 27 = 2
    omega
  · refine ⟨9, by decide, ?_⟩
    change (512 * n) % 27 = 2
    omega
  · refine ⟨10, by decide, ?_⟩
    change (1024 * n) % 27 = 2
    omega

/-- The inverse gate coordinates, with no rounding error. -/
theorem coordinates (n d : Nat) (h : (2^d*n) % 27 = 2) :
    ∃ k : Nat, 2^d*n = 2+27*k ∧
      3*(10+144*k)+2 = 16*(2^d*n) ∧
      152+2187*k+10 = 81*(2^d*n) := by
  refine ⟨(2^d*n)/27, ?_, ?_, ?_⟩ <;> omega

/-- Exact affordability test for a sparse-to-sparse gate. The upper
bound B is the original wallet, not the current intermediate vertex. -/
theorem price_iff (n d k B : Nat) (h : 2^d*n = 2+27*k) :
    10+144*k < B ↔ 16*(2^d*n) < 3*B+2 := by omega

/-- The construction has a uniform finite price bound; actual admission
and sparse survival are deliberately not inferred from this bound. -/
theorem gate_exists (n : Nat) (hn : n % 3 ≠ 0) :
    ∃ d k : Nat, d ≤ 17 ∧ 2^d*n = 2+27*k ∧
      3*(10+144*k)+2 = 16*(2^d*n) ∧
      152+2187*k+10 = 81*(2^d*n) := by
  obtain ⟨d, hd, h⟩ := phase_exists n hn
  obtain ⟨k, hk, hp, hu⟩ := coordinates n d h
  exact ⟨d,k,hd,hk,hp,hu⟩

/-- A zero-phase obstruction: divisible-by-three vertices have no
pure-doubling seed for this family. -/
theorem no_phase_of_three (n d : Nat) (h : n % 3 = 0) :
    (2^d*n) % 27 ≠ 2 := by
  intro he
  have hm : (2^d*n) % 3 = 0 := by rw [Nat.mul_mod, h]; simp
  omega

#print axioms phase_exists
#print axioms coordinates
#print axioms price_iff
#print axioms gate_exists
#print axioms no_phase_of_three
/-- Local arithmetic map, definitionally identical to the engine shortcut.
Keeping this core Mathlib-free permits an independent lightweight replay. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3*n+1)/2

def walk : Nat → Nat → Nat
  | 0, x => x
  | d+1, x => walk d (step x)

theorem step_double (n : Nat) : step (2*n) = n := by
  unfold step
  split <;> omega

theorem lift_walk (d n : Nat) : walk d (2^d*n) = n := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    rw [Nat.pow_succ, show 2^d*2*n = 2*(2^d*n) by
      rw [Nat.mul_comm (2^d) 2, Nat.mul_assoc]]
    exact (show walk d (step (2*(2^d*n))) = n by rw [step_double, ih])

private theorem step_left1 (k : Nat) : step (10+144*k) = 5+72*k := by
  unfold step; split <;> omega
private theorem step_left2 (k : Nat) : step (5+72*k) = 8+108*k := by
  unfold step; split <;> omega
private theorem step_left3 (k : Nat) : step (8+108*k) = 4+54*k := by
  unfold step; split <;> omega
private theorem step_left4 (k : Nat) : step (4+54*k) = 2+27*k := by
  unfold step; split <;> omega
private theorem step_right1 (k : Nat) : step (89+1296*k) = 134+1944*k := by
  unfold step; split <;> omega
private theorem step_right2 (k : Nat) : step (134+1944*k) = 67+972*k := by
  unfold step; split <;> omega
private theorem step_right3 (k : Nat) : step (67+972*k) = 101+1458*k := by
  unfold step; split <;> omega
private theorem step_right4 (k : Nat) : step (101+1458*k) = 152+2187*k := by
  unfold step; split <;> omega

theorem normalize_left (k : Nat) : walk 4 (10+144*k) = 2+27*k := by
  simp only [walk, step_left1, step_left2, step_left3, step_left4]

theorem normalize_right (k : Nat) : walk 4 (9*(10+144*k)-1) = 152+2187*k := by
  rw [show 9*(10+144*k)-1 = 89+1296*k by omega]
  simp only [walk, step_right1, step_right2, step_right3, step_right4]

theorem walk_label {P : Nat → Prop} (hp : ∀ n, P n ↔ P (step n))
    (d n : Nat) : P n ↔ P (walk d n) := by
  induction d generalizing n with
  | zero => exact Iff.rfl
  | succ d ih => exact (hp n).trans (ih (step n))

/-- The paid profile gate transports any dyadic-phase vertex n to the
explicit affine destination. This does not assert that the gate is paid. -/
theorem gate_transport {P : Nat → Prop} (hp : ∀ n, P n ↔ P (step n))
    (n d k : Nat) (phase : 2^d*n = 2+27*k)
    (paid : P (10+144*k) ↔ P (9*(10+144*k)-1)) :
    P n ↔ P (81*(2^d*n)-10) := by
  have lift := walk_label hp d (2^d*n)
  rw [lift_walk] at lift
  have lo := walk_label hp 4 (10+144*k)
  rw [normalize_left, ← phase] at lo
  have hi := walk_label hp 4 (9*(10+144*k)-1)
  rw [normalize_right] at hi
  have e : 152+2187*k = 81*(2^d*n)-10 := by omega
  rw [e] at hi
  exact lift.symm.trans (lo.symm.trans (paid.trans hi))

#print axioms step_double
#print axioms lift_walk
#print axioms normalize_left
#print axioms normalize_right
#print axioms walk_label
#print axioms gate_transport

/-- The dyadic phase repeats every eighteen doublings. -/
theorem phase_period (n d : Nat) :
    (2^(d+18)*n) % 27 = (2^d*n) % 27 := by
  rw [Nat.pow_add, show 2^d * 2^18 * n = 2^18 * (2^d*n) by
    rw [Nat.mul_comm (2^d) (2^18), Nat.mul_assoc]]
  rw [Nat.mul_mod]
  change (1 * ((2^d*n)%27)) % 27 = (2^d*n)%27
  simp

/-- The worst-case bound 17 cannot be improved for pure dyadic lifts. -/
theorem phase_bound_sharp (d : Nat) (hd : d < 17) :
    (2^d*4) % 27 ≠ 2 := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst d <;> decide

#print axioms phase_period
#print axioms phase_bound_sharp

/-- A complete one-gate comparison certificate: start with an actual
source iterate, generate a gate by its dyadic phase, and match its normalized
destination with the target orbit. The only external obligation is payment. -/
theorem one_gate_bridge {P : Nat → Prop} (hp : ∀ n, P n ↔ P (step n))
    (B a d k r s : Nat) (phase : 2^d*(walk a B) = 2+27*k)
    (meeting : walk r (81*(2^d*(walk a B))-10) = walk s (9*B-1))
    (paid : P (10+144*k) ↔ P (9*(10+144*k)-1)) :
    P B ↔ P (9*B-1) := by
  have ht := gate_transport hp (walk a B) d k phase paid
  have hl := walk_label hp r (81*(2^d*(walk a B))-10)
  rw [meeting] at hl
  exact (walk_label hp a B).trans (ht.trans (hl.trans (walk_label hp s (9*B-1)).symm))

#print axioms one_gate_bridge

end Collatz.InverseGatePhase
