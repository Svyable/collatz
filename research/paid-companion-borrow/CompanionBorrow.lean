/-! # Unbounded forward borrow on the 741 companion cylinder -/
namespace CompanionBorrow

def shortcut (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def iterate : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iterate k (shortcut n)

theorem iterate_add (j k n : Nat) :
    iterate (j+k) n = iterate k (iterate j n) := by
  induction j generalizing n with
  | zero => simp [iterate]
  | succ j ih => rw [Nat.succ_add]; simpa only [iterate] using ih (shortcut n)

theorem odd_stride_dvd (A c k : Nat) (hc : c % 2 = 1) :
    ∃ t, 2^k ∣ A+c*t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t,q,hq⟩ := ih
    by_cases he : q % 2 = 0
    · refine ⟨t, q/2, ?_⟩
      rw [hq, Nat.pow_succ, Nat.mul_assoc]
      have heq : q = 2*(q/2) := by omega
      exact congrArg (fun z => 2^k * z) heq
    · refine ⟨t+2^k, (q+c)/2, ?_⟩
      rw [Nat.mul_add, ← Nat.add_assoc, hq, Nat.mul_comm c (2^k), ← Nat.mul_add,
        Nat.pow_succ, Nat.mul_assoc]
      have heq : q+c = 2*((q+c)/2) := by omega
      exact congrArg (fun z => 2^k*z) heq

theorem odd_run_lower (j q : Nat) (hq : 0 < q) :
    2^j*q-1 ≤ iterate j (2^j*q-1) := by
  induction j generalizing q with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have h : 0 < 2^j*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have hsplit : 2^(j+1)*q = 2*(2^j*q) := by
      simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hs : shortcut (2^(j+1)*q-1) = 2^j*(3*q)-1 := by
      have h3 : 2^j * (3*q) = 3*(2^j*q) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      unfold shortcut
      rw [hsplit,h3]
      split <;> omega
    have hmono : 2^(j+1)*q-1 ≤ 2^j*(3*q)-1 := by
      rw [hsplit]
      have h3 : 2^j * (3*q) = 3*(2^j*q) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    exact Nat.le_trans hmono (by simpa only [iterate, hs] using ih (3*q) (by omega))

def parent (t : Nat) : Nat := 106714 + 589824*t

def right (t : Nat) : Nat := 9*parent t-1

theorem step0 (t : Nat) : iterate 0 (right t) = 960425 + 5308416*t := by
  unfold right parent iterate; omega

theorem step1 (t : Nat) : iterate 1 (right t) = 1440638 + 7962624*t := by
  rw [show 1 = 0+1 by decide, iterate_add, step0]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step2 (t : Nat) : iterate 2 (right t) = 720319 + 3981312*t := by
  rw [show 2 = 1+1 by decide, iterate_add, step1]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step3 (t : Nat) : iterate 3 (right t) = 1080479 + 5971968*t := by
  rw [show 3 = 2+1 by decide, iterate_add, step2]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step4 (t : Nat) : iterate 4 (right t) = 1620719 + 8957952*t := by
  rw [show 4 = 3+1 by decide, iterate_add, step3]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step5 (t : Nat) : iterate 5 (right t) = 2431079 + 13436928*t := by
  rw [show 5 = 4+1 by decide, iterate_add, step4]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step6 (t : Nat) : iterate 6 (right t) = 3646619 + 20155392*t := by
  rw [show 6 = 5+1 by decide, iterate_add, step5]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step7 (t : Nat) : iterate 7 (right t) = 5469929 + 30233088*t := by
  rw [show 7 = 6+1 by decide, iterate_add, step6]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step8 (t : Nat) : iterate 8 (right t) = 8204894 + 45349632*t := by
  rw [show 8 = 7+1 by decide, iterate_add, step7]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step9 (t : Nat) : iterate 9 (right t) = 4102447 + 22674816*t := by
  rw [show 9 = 8+1 by decide, iterate_add, step8]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step10 (t : Nat) : iterate 10 (right t) = 6153671 + 34012224*t := by
  rw [show 10 = 9+1 by decide, iterate_add, step9]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step11 (t : Nat) : iterate 11 (right t) = 9230507 + 51018336*t := by
  rw [show 11 = 10+1 by decide, iterate_add, step10]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step12 (t : Nat) : iterate 12 (right t) = 13845761 + 76527504*t := by
  rw [show 12 = 11+1 by decide, iterate_add, step11]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step13 (t : Nat) : iterate 13 (right t) = 20768642 + 114791256*t := by
  rw [show 13 = 12+1 by decide, iterate_add, step12]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step14 (t : Nat) : iterate 14 (right t) = 10384321 + 57395628*t := by
  rw [show 14 = 13+1 by decide, iterate_add, step13]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step15 (t : Nat) : iterate 15 (right t) = 15576482 + 86093442*t := by
  rw [show 15 = 14+1 by decide, iterate_add, step14]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem step16 (t : Nat) : iterate 16 (right t) = 7788241 + 43046721*t := by
  rw [show 16 = 15+1 by decide, iterate_add, step15]
  simp only [iterate]; unfold shortcut; split <;> omega

theorem above_stem (j t : Nat) (hj : j ≤ 16) : parent t < iterate j (right t) := by
  have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [step0]; unfold parent; omega
  · rw [step1]; unfold parent; omega
  · rw [step2]; unfold parent; omega
  · rw [step3]; unfold parent; omega
  · rw [step4]; unfold parent; omega
  · rw [step5]; unfold parent; omega
  · rw [step6]; unfold parent; omega
  · rw [step7]; unfold parent; omega
  · rw [step8]; unfold parent; omega
  · rw [step9]; unfold parent; omega
  · rw [step10]; unfold parent; omega
  · rw [step11]; unfold parent; omega
  · rw [step12]; unfold parent; omega
  · rw [step13]; unfold parent; omega
  · rw [step14]; unfold parent; omega
  · rw [step15]; unfold parent; omega
  · rw [step16]; unfold parent; omega

/-- No fixed forward clock makes the right arm drop below its actual parent, even on
the cylinder k = 741 mod 4096. Counterexamples are cofinal. -/
theorem no_uniform_right_forward (K L : Nat) :
    ∃ t ≥ L, 10+144*(741+4096*t) = parent t ∧
      shortcut (parent t) < parent t ∧
      ∀ j ≤ K, parent t < iterate j (right t) := by
  obtain ⟨v,q,hq⟩ := odd_stride_dvd (7788242+43046721*L) 43046721 K (by decide)
  let t := L+v
  have hsum : 7788242+43046721*t = 2^K*q := by
    unfold t
    rw [Nat.mul_add, ← Nat.add_assoc, hq]
  have hqpos : 0 < q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hsum
      omega
    · omega
  have hleft : shortcut (parent t) < parent t := by
    unfold parent shortcut; split <;> omega
  refine ⟨t, by unfold t; omega, by unfold parent; omega, hleft, ?_⟩
  intro j hj
  by_cases hsmall : j ≤ 16
  · exact above_stem j t hsmall
  · let d := j-16
    have heq : j = 16+d := by unfold d; omega
    have hdk : d ≤ K := by unfold d; omega
    have hpower : 2^K = 2^d * 2^(K-d) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have htq : 7788241+43046721*t = 2^d*(2^(K-d)*q)-1 := by
      rw [hpower, Nat.mul_assoc] at hsum
      omega
    have hq' : 0 < 2^(K-d)*q := Nat.mul_pos (Nat.pow_pos (by decide)) hqpos
    rw [heq, iterate_add, step16, htq]
    have ha := above_stem 16 t (by decide)
    rw [step16, htq] at ha
    exact Nat.lt_of_lt_of_le ha (odd_run_lower d _ hq')

#print axioms odd_stride_dvd
#print axioms odd_run_lower
#print axioms no_uniform_right_forward

end CompanionBorrow

