import Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace SparseUpperResidual

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def orbit (h n : Nat) : Nat :=
  match h with
  | 0 => n
  | k+1 => step (orbit k n)

theorem step_growth (n : Nat) : 2*(step n+1) ≤ 3*(n+1) := by
  unfold step
  split <;> omega

theorem orbit_growth (h n : Nat) :
    2^h*(orbit h n+1) ≤ 3^h*(n+1) := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    change 2^(h+1)*(step (orbit h n)+1) ≤ 3^(h+1)*(n+1)
    calc
      _ = 2^h*(2*(step (orbit h n)+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2^h*(3*(orbit h n+1)) := Nat.mul_le_mul_left _ (step_growth _)
      _ = 3*(2^h*(orbit h n+1)) := by ac_rfl
      _ ≤ 3*(3^h*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

def B : Nat := 5090331610
def Z : Nat := 6*B-1
def U : Nat := 9*B-1
def cap : Nat := B / 196609

theorem wallet_height {h x y : Nat} (hh : h ≤ 33) (fee : 196609*y ≤ B)
    (grow : 2^h*(x+1) ≤ 3^h*(y+1)) : x < Z := by
  have hc : y ≤ cap := Nat.le_div_iff_mul_le (by decide) |>.mpr (by
    simpa [Nat.mul_comm] using fee)
  have e : 33-h+h=33 := Nat.sub_add_cancel hh
  have m : (2:Nat)^(33-h) ≤ 3^(33-h) := Nat.pow_le_pow_left (by decide) _
  have bd : (2:Nat)^33*(x+1) ≤ 3^33*(cap+1) := calc
    _ = 2^(33-h)*(2^h*(x+1)) := by rw [← Nat.mul_assoc, ← Nat.pow_add, e]
    _ ≤ 2^(33-h)*(3^h*(y+1)) := Nat.mul_le_mul_left _ grow
    _ ≤ 3^(33-h)*(3^h*(y+1)) := Nat.mul_le_mul_right _ m
    _ = 3^33*(y+1) := by rw [← Nat.mul_assoc, ← Nat.pow_add, e]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ hc)
  have sep : (3:Nat)^33*(cap+1) < 2^33*(Z+1) := by decide
  have lt := Nat.lt_of_le_of_lt bd sep
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left lt)

theorem no_wallet_ancestor {y h : Nat} (hh : h ≤ 33) (fee : 196609*y ≤ B) :
    orbit h y < Z := wallet_height hh fee (orbit_growth h y)

theorem no_upper_bank {d h u y : Nat} (hh : h ≤ 33) (fee : 196609*y ≤ B)
    (sy : y+1=2^h*u) (target : 3^h*u=2^d*Z+1) : False := by
  have hd : Z ≤ 2^d*Z := by
    have hp : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
    have m := Nat.mul_le_mul_right Z (show 1 ≤ (2:Nat)^d from hp)
    simpa using m
  have grow : 2^h*(Z+1) ≤ 3^h*(y+1) := calc
    _ ≤ 2^h*(2^d*Z+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hd)
    _ = _ := by rw [← target, sy]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact (Nat.lt_irrefl Z) (wallet_height hh fee grow)

theorem upper_no_forward : ∀ i : Fin 34, B < 196609*orbit i U := by decide

theorem arithmetic_pin : B = 10+144*(1045+1024*34520) ∧
    507903+497664*34520 = (2:Nat)^34-1 ∧
    (B/144)%19683 ≠ 12374 ∧ B.log2+1=33 ∧ (B+1).log2=32 ∧ Z < U := by decide

theorem sparse_source_survives : ∀ i : Fin 35,
    (2:Nat)^34-1 ≤ orbit i ((2:Nat)^34-1) := by decide

theorem first_parent_long_pay :
    orbit 94 B = 20500 ∧ orbit 261 U = 13724 ∧
    196609*20500 ≤ B ∧ 196609*13724 ≤ B := by decide

def slope (h n : Nat) : Nat :=
  match h with
  | 0 => 1
  | k+1 => if orbit k n % 2 = 0 then slope k n else 3*slope k n

theorem step_shift (n a : Nat) :
    step (n+2*a) = step n + (if n%2=0 then a else 3*a) := by
  unfold step
  by_cases h : n%2=0
  · have he : (n+2*a)%2=0 := by omega
    simp only [ite_eq_left h, ite_eq_left he]
    omega
  · have he : (n+2*a)%2≠0 := by omega
    simp only [ite_eq_right h, ite_eq_right he]
    omega

theorem orbit_shift (h n t : Nat) :
    orbit h (n+2^h*t)=orbit h n+slope h n*t := by
  induction h generalizing n t with
  | zero => simp [orbit,slope]
  | succ h ih =>
    have eq : n+2^(h+1)*t=n+2^h*(2*t) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [eq]
    change step (orbit h (n+2^h*(2*t))) = step (orbit h n)+slope (h+1) n*t
    rw [ih,show slope h n*(2*t)=2*(slope h n*t) by ac_rfl,step_shift]
    rw [slope]
    by_cases hz : orbit h n % 2 = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]
      ac_rfl

def lowerBase : Nat := ((2:Nat)^199-2)/27

theorem lower_arm_paid_progression (t : Nat) :
    196609*orbit 81 (lowerBase+2^81*t) ≤ lowerBase+2^81*t := by
  rw [orbit_shift, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))

end SparseUpperResidual
#print axioms SparseUpperResidual.no_wallet_ancestor
#print axioms SparseUpperResidual.no_upper_bank
#print axioms SparseUpperResidual.upper_no_forward
#print axioms SparseUpperResidual.arithmetic_pin
#print axioms SparseUpperResidual.sparse_source_survives
#print axioms SparseUpperResidual.first_parent_long_pay
#print axioms SparseUpperResidual.lower_arm_paid_progression
