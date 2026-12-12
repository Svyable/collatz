import Lean
namespace CrossLength

/-- Valid positive inverse paths for the shortcut map, tracking odd inverse
edges and whether an even inverse edge occurs. -/
inductive Back (y : Nat) : Nat → Bool → Nat → Prop where
  | start (pos : 0 < y) : Back y 0 false y
  | even {j e z} : Back y j e z → Back y j true (2*z)
  | odd {j e z x} : Back y j e z →
      3*(x+1) = 2*(z+1) → Back y (j+1) e x

theorem scaled {y j e x} (path : Back y j e x) :
    2^j * (y+1) ≤ 3^j * (x+1) ∧
    (e = true → 2 * (2^j * (y+1)) ≤ 3^j * (x+2)) := by
  induction path with
  | start pos => simp
  | @even j e z _ ih =>
    constructor
    · exact Nat.le_trans ih.1 (Nat.mul_le_mul_left _ (by omega))
    · intro _
      calc
        2 * (2^j * (y+1)) ≤ 2 * (3^j * (z+1)) := Nat.mul_le_mul_left _ ih.1
        _ = 3^j * (2*z+2) := by
          rw [show 2*z+2 = 2*(z+1) by omega]
          ac_rfl
  | @odd j e z x _ eq ih =>
    constructor
    · calc
        2^(j+1)*(y+1) = 2*(2^j*(y+1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2*(3^j*(z+1)) := Nat.mul_le_mul_left _ ih.1
        _ = 3^(j+1)*(x+1) := by
          rw [Nat.pow_succ, Nat.mul_assoc, eq]
          ac_rfl
    · intro he
      calc
        2*(2^(j+1)*(y+1)) = 2*(2*(2^j*(y+1))) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2*(3^j*(z+2)) := Nat.mul_le_mul_left _ (ih.2 he)
        _ = 3^j*(2*(z+2)) := by ac_rfl
        _ ≤ 3^j*(3*(x+2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3^(j+1)*(x+2) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem surplus_one_no_even {n y r x : Nat}
    (orig : 2^r*(y+1) = 3^r*(n+1)) (hn : n ≥ 2)
    (path : Back y (r+1) true x) : n ≤ x := by
  have h := (scaled path).2 rfl
  have he : 2*(2^(r+1)*(y+1)) = 3^r*(4*(n+1)) := by
    calc
      _ = 4*(2^r*(y+1)) := by
        rw [Nat.pow_succ]
        calc
          _ = 2*(2*(2^r*(y+1))) := by ac_rfl
          _ = _ := by rw [← Nat.mul_assoc]
      _ = _ := by rw [orig]; ac_rfl
  rw [he, Nat.pow_succ, Nat.mul_assoc] at h
  have hc : 4*(n+1) ≤ 3*(x+2) :=
    Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  omega

#print axioms scaled
#print axioms surplus_one_no_even

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3*n+1)/2

def iter : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iter k (step n)

theorem higher_left (q : Nat) :
    iter 4 (5695 + 11664*q) = 28835 + 59049*q := by
  have h0 : step (5695 + 11664 * q) = 8543 + 17496 * q := by
    unfold step
    split <;> omega
  have h1 : step (8543 + 17496 * q) = 12815 + 26244 * q := by
    unfold step
    split <;> omega
  have h2 : step (12815 + 26244 * q) = 19223 + 39366 * q := by
    unfold step
    split <;> omega
  have h3 : step (19223 + 39366 * q) = 28835 + 59049 * q := by
    unfold step
    split <;> omega
  simp only [iter, h0, h1, h2, h3]

theorem higher_right (q : Nat) :
    iter 13 (3999 + 8192*q) = 28835 + 59049*q := by
  have h0 : step (3999 + 8192 * q) = 5999 + 12288 * q := by
    unfold step
    split <;> omega
  have h1 : step (5999 + 12288 * q) = 8999 + 18432 * q := by
    unfold step
    split <;> omega
  have h2 : step (8999 + 18432 * q) = 13499 + 27648 * q := by
    unfold step
    split <;> omega
  have h3 : step (13499 + 27648 * q) = 20249 + 41472 * q := by
    unfold step
    split <;> omega
  have h4 : step (20249 + 41472 * q) = 30374 + 62208 * q := by
    unfold step
    split <;> omega
  have h5 : step (30374 + 62208 * q) = 15187 + 31104 * q := by
    unfold step
    split <;> omega
  have h6 : step (15187 + 31104 * q) = 22781 + 46656 * q := by
    unfold step
    split <;> omega
  have h7 : step (22781 + 46656 * q) = 34172 + 69984 * q := by
    unfold step
    split <;> omega
  have h8 : step (34172 + 69984 * q) = 17086 + 34992 * q := by
    unfold step
    split <;> omega
  have h9 : step (17086 + 34992 * q) = 8543 + 17496 * q := by
    unfold step
    split <;> omega
  have h10 : step (8543 + 17496 * q) = 12815 + 26244 * q := by
    unfold step
    split <;> omega
  have h11 : step (12815 + 26244 * q) = 19223 + 39366 * q := by
    unfold step
    split <;> omega
  have h12 : step (19223 + 39366 * q) = 28835 + 59049 * q := by
    unfold step
    split <;> omega
  simp only [iter, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem unequal_clock_cylinder (q : Nat) :
    0 < 3999 + 8192*q ∧ 3999 + 8192*q < 5695 + 11664*q ∧
    iter 4 (5695 + 11664*q) = iter 13 (3999 + 8192*q) := by
  exact ⟨by omega, by omega, (higher_left q).trans (higher_right q).symm⟩

#print axioms unequal_clock_cylinder
end CrossLength
