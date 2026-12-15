import Lean
namespace CollatzCompensation
def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => iter k (step n)

theorem no_descent_at_supercritical_slope {n x A D B : Nat}
    (hd : 0 < D) (h : D ≤ A) (ident : D*x = A*n+B) : n ≤ x := by
  have hh : D*n ≤ A*n := Nat.mul_le_mul_right n h
  exact Nat.le_of_mul_le_mul_left (by omega : D*n ≤ D*x) hd

theorem descent_beyond_offset {n x A D B : Nat}
    (hs : A < D) (hn : B < n) (ident : D*x = A*n+B) : x < n := by
  have hm := Nat.mul_le_mul_right n (show A+1 ≤ D by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hp : D*x < D*n := by omega
  exact Nat.lt_of_mul_lt_mul_left hp

theorem one_contracting_block (q : Nat) :
    iter 3 (507+1024*q) = 571+1152*q ∧
    iter 6 (507+1024*q) = 643+1296*q ∧
    iter 10 (507+1024*q) = 362+729*q ∧
    362+729*q < 507+1024*q := by
  have h0 : step (507 + 1024*q) = 761 + 1536*q := by
    unfold step
    split <;> omega
  have h1 : step (761 + 1536*q) = 1142 + 2304*q := by
    unfold step
    split <;> omega
  have h2 : step (1142 + 2304*q) = 571 + 1152*q := by
    unfold step
    split <;> omega
  have h3 : step (571 + 1152*q) = 857 + 1728*q := by
    unfold step
    split <;> omega
  have h4 : step (857 + 1728*q) = 1286 + 2592*q := by
    unfold step
    split <;> omega
  have h5 : step (1286 + 2592*q) = 643 + 1296*q := by
    unfold step
    split <;> omega
  have h6 : step (643 + 1296*q) = 965 + 1944*q := by
    unfold step
    split <;> omega
  have h7 : step (965 + 1944*q) = 1448 + 2916*q := by
    unfold step
    split <;> omega
  have h8 : step (1448 + 2916*q) = 724 + 1458*q := by
    unfold step
    split <;> omega
  have h9 : step (724 + 1458*q) = 362 + 729*q := by
    unfold step
    split <;> omega
  simp only [iter, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact ⟨trivial, trivial, trivial, by omega⟩

#print axioms no_descent_at_supercritical_slope
#print axioms descent_beyond_offset
#print axioms one_contracting_block
end CollatzCompensation
