import Collatz.AffineAlgebra

/-! Generalized CRT aligns independent affine parameter domains.
Only positive slopes enter the CRT overlap equivalence. Certificates
are still paid by actual meeting proofs, never by congruence alone. -/
namespace Collatz.AffineAlignment
open Collatz.AffineAtlas Collatz.AffineAlgebra

def Overlap (r s : Ray) : Prop := ∃ u v : ℕ, r.eval u = s.eval v

/-- Exact CRT overlap test, including rays whose intercept is not reduced. -/
theorem overlap_iff_gcd (r s : Ray) (hr : 0 < r.b) (hs : 0 < s.b) :
    Overlap r s ↔ r.a ≡ s.a [MOD Nat.gcd r.b s.b] := by
  constructor
  · rintro ⟨u,v,h⟩
    let g := Nat.gcd r.b s.b
    have hl : r.eval u ≡ r.a [MOD g] := by
      change r.a + r.b*u ≡ r.a [MOD g]
      exact Nat.add_modEq_left_iff.mpr ((Nat.gcd_dvd_left r.b s.b).trans (dvd_mul_right r.b u))
    have hh : s.eval v ≡ s.a [MOD g] := by
      change s.a + s.b*v ≡ s.a [MOD g]
      exact Nat.add_modEq_left_iff.mpr ((Nat.gcd_dvd_right r.b s.b).trans (dvd_mul_right s.b v))
    rw [h] at hl
    exact hl.symm.trans hh
  · intro h
    let z := Nat.chineseRemainder' h
    let L := Nat.lcm r.b s.b
    have hL : 0 < L := Nat.lcm_pos hr hs
    let N := r.a + s.a + 1
    let w := z.val + L*N
    have hmul : 1*N ≤ L*N := Nat.mul_le_mul_right N (by omega)
    have hw1 : r.a ≤ w := by
      dsimp [w,N] at *
      omega
    have hw2 : s.a ≤ w := by
      dsimp [w,N] at *
      omega
    have h1 : w ≡ r.a [MOD r.b] := by
      have hshift : w ≡ z.val [MOD r.b] :=
        Nat.add_modEq_left_iff.mpr ((Nat.dvd_lcm_left r.b s.b).trans (dvd_mul_right L N))
      exact hshift.trans z.property.1
    have h2 : w ≡ s.a [MOD s.b] := by
      have hshift : w ≡ z.val [MOD s.b] :=
        Nat.add_modEq_left_iff.mpr ((Nat.dvd_lcm_right r.b s.b).trans (dvd_mul_right L N))
      exact hshift.trans z.property.2
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add hw1).mp h1.symm
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add hw2).mp h2.symm
    exact ⟨u,v,by simpa only [Ray.eval] using hu.symm.trans hv⟩

def leftStride (r s : Ray) : ℕ := Nat.lcm r.b s.b / r.b
def rightStride (r s : Ray) : ℕ := Nat.lcm r.b s.b / s.b

theorem common_stride (r s : Ray) :
    r.b * leftStride r s = Nat.lcm r.b s.b ∧
    s.b * rightStride r s = Nat.lcm r.b s.b := by
  constructor
  · unfold leftStride
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_lcm_left r.b s.b)
  · unfold rightStride
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_lcm_right r.b s.b)

def Aligned (r s : Ray) (u p v q : ℕ) : Prop :=
  substitute r u p = substitute s v q

theorem aligned_iff_coefficients (r s : Ray) (u p v q : ℕ) :
    Aligned r s u p v q ↔ r.eval u = s.eval v ∧ r.b*p = s.b*q := by
  unfold Aligned substitute Ray.eval
  simp

/-- Exact certificate composition after independently changing both parameters. -/
theorem aligned_compose {a b c d : Ray} {u p v q : ℕ}
    (h : UniformMeet a b) (h' : UniformMeet c d) (ha : Aligned b c u p v q) :
    UniformMeet (substitute a u p) (substitute d v q) := by
  have hl := uniform_substitute h u p
  have hr := uniform_substitute h' v q
  change substitute b u p = substitute c v q at ha
  rw [ha] at hl
  exact uniform_trans hl hr

theorem aligned_contract {a b c d : Ray} {u p v q : ℕ}
    (h : UniformMeet a b) (h' : UniformMeet c d) (ha : Aligned b c u p v q)
    (hs : Smaller (substitute a u p) (substitute d v q)) :
    Contract (substitute a u p) (substitute d v q) :=
  ⟨aligned_compose h h' ha,hs⟩

theorem canonical_alignment_exists (r s : Ray) (hr : 0 < r.b) (hs : 0 < s.b) :
    (∃ u v, Aligned r s u (leftStride r s) v (rightStride r s)) ↔
      r.a ≡ s.a [MOD Nat.gcd r.b s.b] := by
  rw [← overlap_iff_gcd r s hr hs]
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u,v,((aligned_iff_coefficients _ _ _ _ _ _).mp h).1⟩
  · rintro ⟨u,v,h⟩
    have hh := common_stride r s
    exact ⟨u,v,(aligned_iff_coefficients _ _ _ _ _ _).mpr ⟨h,hh.1.trans hh.2.symm⟩⟩

private def cert319 : Certificate := ⟨⟨319,1536⟩,⟨239,1152⟩,⟨911,4374⟩,8,6⟩
private theorem valid319 : Valid cert319 := by decide
private def cert895 : Certificate := ⟨⟨895,1536⟩,⟨671,1152⟩,⟨3827,6561⟩,9,7⟩
private theorem valid895 : Valid cert895 := by decide
private def cert1087 : Certificate := ⟨⟨1087,1536⟩,⟨815,1152⟩,⟨3098,4374⟩,8,6⟩
private theorem valid1087 : Valid cert1087 := by decide

theorem escape_4347 : BasinFloor.EscapeRay 4347 98304 := by
  have h : UniformMeet (⟨4347,12288⟩ : Ray) (⟨5503,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨5503,15552⟩ : Ray) cert895.root 0 8 3 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨4347,12288⟩ : Ray) 0 8)
      (substitute cert895.smaller 3 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid895) ha hs)

theorem escape_10567 : BasinFloor.EscapeRay 10567 98304 := by
  have h : UniformMeet (⟨10567,12288⟩ : Ray) (⟨13375,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨13375,15552⟩ : Ray) cert1087.root 0 8 8 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨10567,12288⟩ : Ray) 0 8)
      (substitute cert1087.smaller 8 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid1087) ha hs)

theorem escape_16635 : BasinFloor.EscapeRay 16635 98304 := by
  have h : UniformMeet (⟨4347,12288⟩ : Ray) (⟨5503,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨5503,15552⟩ : Ray) cert1087.root 1 8 13 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨4347,12288⟩ : Ray) 1 8)
      (substitute cert1087.smaller 13 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid1087) ha hs)

theorem escape_31047 : BasinFloor.EscapeRay 31047 98304 := by
  have h : UniformMeet (⟨6471,12288⟩ : Ray) (⟨8191,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨8191,15552⟩ : Ray) cert895.root 2 8 25 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨6471,12288⟩ : Ray) 2 8)
      (substitute cert895.smaller 25 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid895) ha hs)

theorem escape_33019 : BasinFloor.EscapeRay 33019 98304 := by
  have h : UniformMeet (⟨8443,12288⟩ : Ray) (⟨10687,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨10687,15552⟩ : Ray) cert319.root 2 8 27 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨8443,12288⟩ : Ray) 2 8)
      (substitute cert319.smaller 27 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid319) ha hs)

theorem escape_43335 : BasinFloor.EscapeRay 43335 98304 := by
  have h : UniformMeet (⟨6471,12288⟩ : Ray) (⟨8191,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨8191,15552⟩ : Ray) cert1087.root 3 8 35 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨6471,12288⟩ : Ray) 3 8)
      (substitute cert1087.smaller 35 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid1087) ha hs)

theorem escape_59719 : BasinFloor.EscapeRay 59719 98304 := by
  have h : UniformMeet (⟨10567,12288⟩ : Ray) (⟨13375,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨13375,15552⟩ : Ray) cert319.root 4 8 49 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨10567,12288⟩ : Ray) 4 8)
      (substitute cert319.smaller 49 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid319) ha hs)

theorem escape_65787 : BasinFloor.EscapeRay 65787 98304 := by
  have h : UniformMeet (⟨4347,12288⟩ : Ray) (⟨5503,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨5503,15552⟩ : Ray) cert319.root 5 8 54 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨4347,12288⟩ : Ray) 5 8)
      (substitute cert319.smaller 54 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid319) ha hs)

theorem escape_69883 : BasinFloor.EscapeRay 69883 98304 := by
  have h : UniformMeet (⟨8443,12288⟩ : Ray) (⟨10687,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨10687,15552⟩ : Ray) cert895.root 5 8 57 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨8443,12288⟩ : Ray) 5 8)
      (substitute cert895.smaller 57 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid895) ha hs)

theorem escape_82171 : BasinFloor.EscapeRay 82171 98304 := by
  have h : UniformMeet (⟨8443,12288⟩ : Ray) (⟨10687,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨10687,15552⟩ : Ray) cert1087.root 6 8 67 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨8443,12288⟩ : Ray) 6 8)
      (substitute cert1087.smaller 67 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid1087) ha hs)

theorem escape_92487 : BasinFloor.EscapeRay 92487 98304 := by
  have h : UniformMeet (⟨6471,12288⟩ : Ray) (⟨8191,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨8191,15552⟩ : Ray) cert319.root 7 8 76 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨6471,12288⟩ : Ray) 7 8)
      (substitute cert319.smaller 76 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid319) ha hs)

theorem escape_96583 : BasinFloor.EscapeRay 96583 98304 := by
  have h : UniformMeet (⟨10567,12288⟩ : Ray) (⟨13375,15552⟩ : Ray) :=
    uniform_of_trace (i := 6) (by decide)
  have ha : Aligned (⟨13375,15552⟩ : Ray) cert895.root 7 8 79 81 := by
    unfold Aligned
    decide
  have hs : Smaller (substitute (⟨10567,12288⟩ : Ray) 7 8)
      (substitute cert895.smaller 79 81) := by
    unfold Smaller
    decide
  exact contract_escape (aligned_contract h (uniform_of_valid valid895) ha hs)

def DiophantineCovered (n : ℕ) : Prop :=
  n % 98304 = 4347 ∨
  n % 98304 = 10567 ∨
  n % 98304 = 16635 ∨
  n % 98304 = 31047 ∨
  n % 98304 = 33019 ∨
  n % 98304 = 43335 ∨
  n % 98304 = 59719 ∨
  n % 98304 = 65787 ∨
  n % 98304 = 69883 ∨
  n % 98304 = 82171 ∨
  n % 98304 = 92487 ∨
  n % 98304 = 96583

private theorem escape_of_residue {n r : ℕ}
    (h : n % 98304 = r) (he : BasinFloor.EscapeRay r 98304) :
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m := by
  have hn : n = r+98304*(n/98304) := by
    rw [← h]
    exact (Nat.mod_add_div n 98304).symm
  rw [hn]
  exact he (n/98304)

theorem diophantine_covered_escape {n : ℕ} (h : DiophantineCovered n) :
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m := by
  unfold DiophantineCovered at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact escape_of_residue h0 escape_4347
  · exact escape_of_residue h1 escape_10567
  · exact escape_of_residue h2 escape_16635
  · exact escape_of_residue h3 escape_31047
  · exact escape_of_residue h4 escape_33019
  · exact escape_of_residue h5 escape_43335
  · exact escape_of_residue h6 escape_59719
  · exact escape_of_residue h7 escape_65787
  · exact escape_of_residue h8 escape_69883
  · exact escape_of_residue h9 escape_82171
  · exact escape_of_residue h10 escape_92487
  · exact escape_of_residue h11 escape_96583

def DiophantineFrontier : Prop :=
  ∀ n : ℕ, 1 < n → BasinFloor.FrontierMask n → ¬ AffineAtlas.Covered n →
    ¬ ComposedCovered n → ¬ DiophantineCovered n →
    ∃ m : ℕ, m < n ∧ BasinFloor.Meet collatzStep n m

theorem collatz_iff_diophantine_frontier : collatzConjecture ↔ DiophantineFrontier := by
  rw [AffineAlgebra.collatz_iff_composed_frontier]
  constructor
  · intro h n hn hm hc hd _
    exact h n hn hm hc hd
  · intro h n hn hm hc hd
    classical
    by_cases he : DiophantineCovered n
    · exact diophantine_covered_escape he
    · exact h n hn hm hc hd he

end Collatz.AffineAlignment

#print axioms Collatz.AffineAlignment.overlap_iff_gcd
#print axioms Collatz.AffineAlignment.common_stride
#print axioms Collatz.AffineAlignment.aligned_iff_coefficients
#print axioms Collatz.AffineAlignment.aligned_compose
#print axioms Collatz.AffineAlignment.aligned_contract
#print axioms Collatz.AffineAlignment.canonical_alignment_exists
#print axioms Collatz.AffineAlignment.escape_4347
#print axioms Collatz.AffineAlignment.escape_10567
#print axioms Collatz.AffineAlignment.escape_16635
#print axioms Collatz.AffineAlignment.escape_31047
#print axioms Collatz.AffineAlignment.escape_33019
#print axioms Collatz.AffineAlignment.escape_43335
#print axioms Collatz.AffineAlignment.escape_59719
#print axioms Collatz.AffineAlignment.escape_65787
#print axioms Collatz.AffineAlignment.escape_69883
#print axioms Collatz.AffineAlignment.escape_82171
#print axioms Collatz.AffineAlignment.escape_92487
#print axioms Collatz.AffineAlignment.escape_96583
#print axioms Collatz.AffineAlignment.diophantine_covered_escape
#print axioms Collatz.AffineAlignment.collatz_iff_diophantine_frontier
