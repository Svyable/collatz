import Collatz.Scaleup.P1

/-! Exact reverse transport for the even-twin one-halving macro on the
section x = 7 mod 12. No termination or global descent premise. -/
namespace Collatz.OneHalvingReverse

open Collatz.Scaleup.P1

/-- A genuine recursive exit, with the witness written without subtraction. -/
def Branch (x y : ℕ) (a b u w : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ u % 2 = 1 ∧ w % 2 = 1 ∧
  x + 1 = 2^(b+1)*u ∧ 3^b*u = 4^a*w+1 ∧ y = 2*(3^a*w)+1

/-- A one-halving recursive step restricted to the invariant section. -/
def Exit (x y : ℕ) : Prop :=
  x % 12 = 7 ∧ ∃ a b u w, Branch x y a b u w

private theorem pow3_factor (k z : ℕ) :
    3^(k+1)*z = 3*(3^k*z) := by rw [pow_succ]; ring

/-- Uniqueness of a ternary valuation decomposition, without an external
factorization theorem. -/
theorem valuation_unique (a b w z : ℕ)
    (hw : w%3 ≠ 0) (hz : z%3 ≠ 0) (h : 3^a*w = 3^b*z) :
    a=b ∧ w=z := by
  induction a generalizing b w z with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b =>
      rw [pow_zero, one_mul, pow3_factor] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow3_factor] at h
      omega
    | succ b =>
      rw [pow3_factor,pow3_factor] at h
      obtain ⟨hab,hwz⟩ := ih b w z hw hz (by omega)
      exact ⟨congrArg Nat.succ hab,hwz⟩

/-- Both witnesses are ternary units on this section. -/
theorem branch_units {x y a b u w : ℕ} (hx : x%12=7)
    (h : Branch x y a b u w) : u%3 ≠ 0 ∧ w%3 ≠ 0 := by
  obtain ⟨ha,hb,hu,hw,hx',he,hy⟩ := h
  constructor
  · intro h0
    have h1 : u = 3*(u/3) := by omega
    rw [h1] at hx'
    have h2 : 2^(b+1)*(3*(u/3)) = 3*(2^(b+1)*(u/3)) := by ring
    rw [h2] at hx'
    omega
  · intro h0
    have h1 : w = 3*(w/3) := by omega
    obtain ⟨k,rfl⟩ : ∃ k, b=k+1 := ⟨b-1,by omega⟩
    rw [pow3_factor,h1] at he
    have h2 : 4^a*(3*(w/3)) = 3*(4^a*(w/3)) := by ring
    rw [h2] at he
    omega

/-- The recursive output is again in the section. -/
theorem branch_section {x y a b u w : ℕ} (h : Branch x y a b u w) :
    y%12=7 := by
  obtain ⟨ha,hb,hu,hw,hx,he,hy⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  have hodd : (3^k*w)%2=1 := odd_mul (odd_pow_three k) hw
  rw [pow3_factor] at hy
  omega

/-- The branch is an actual finite shortcut orbit segment, by the existing
kernel-checked P1 recursion identity. -/
theorem branch_orbit {x y a b u w : ℕ} (h : Branch x y a b u w) :
    collatzStep^[b+2+2*((2*a-2)/2)] x = y := by
  obtain ⟨ha,hb,hu,hw,hx,he,hy⟩ := h
  have hx' : x = 2^(b+1)*u-1 := by omega
  have hp : (2:ℕ)^(2*a) = 4^a := by simp only [pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hwit : 3^((b+1)-1)*u-1 = 2^(2*a)*w := by
    rw [show b+1-1=b by omega,hp,he]
    omega
  have hrec := recursion_step_engine (s := b+1) (up := u) (gm := 2*a) (B := w)
    (by omega) hu (by omega) (by omega) hw hwit
  have he' : (2*a-2)/2+1=a := by omega
  rw [he',← hx',← hy] at hrec
  exact hrec

/-- Recover both valuations and both witnesses uniquely from the output. -/
theorem reverse_unique {x x' y a b u w a' b' u' w' : ℕ}
    (hx : x%12=7) (hx' : x'%12=7)
    (h : Branch x y a b u w) (h' : Branch x' y a' b' u' w') :
    a=a' ∧ b=b' ∧ u=u' ∧ w=w' ∧ x=x' := by
  have units := branch_units hx h
  have units' := branch_units hx' h'
  obtain ⟨ha,hb,hu,hw,hx0,he,hy⟩ := h
  obtain ⟨ha',hb',hu',hw',hx0',he',hy'⟩ := h'
  obtain ⟨rfl,rfl⟩ := valuation_unique a a' w w' units.2 units'.2 (by omega)
  obtain ⟨rfl,rfl⟩ := valuation_unique b b' u u' units.1 units'.1 (he.trans he'.symm)
  exact ⟨rfl,rfl,rfl,rfl,by omega⟩

theorem exit_injective {x x' y : ℕ} (h : Exit x y) (h' : Exit x' y) : x=x' := by
  obtain ⟨hx,a,b,u,w,h⟩ := h
  obtain ⟨hx',a',b',u',w',h'⟩ := h'
  exact (reverse_unique hx hx' h h').2.2.2.2

/-- The exact affine slope is a ratio of a ternary and a dyadic power. -/
theorem branch_slope {x y a b u w : ℕ} (h : Branch x y a b u w) :
    2^b * 4^a * (y-1) + 2^(b+1)*3^a = 3^(b+a)*(x+1) := by
  obtain ⟨ha,hb,hu,hw,hx,he,hy⟩ := h
  have hy' : y-1=2*(3^a*w) := by omega
  rw [hy',hx,pow_add]
  calc
    _ = 2^b*2*3^a*(4^a*w+1) := by rw [pow_succ]; ring
    _ = 2^b*2*3^a*(3^b*u) := by rw [← he]
    _ = _ := by rw [pow_succ]; ring

#print axioms valuation_unique
#print axioms branch_units
#print axioms branch_section
#print axioms branch_orbit
#print axioms reverse_unique
#print axioms exit_injective
#print axioms branch_slope

end Collatz.OneHalvingReverse
