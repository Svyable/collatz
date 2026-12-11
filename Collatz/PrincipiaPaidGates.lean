import Collatz.Engine

/-! Two sparse paid gates close the original profile comparison on an
affine progression. The source survival obligations are explicit;
canonical request rows are independently replayed at the pinned upstream
commit. No assertion that every parameter is sparse. -/

namespace Collatz.PrincipiaPaidGates

def B (t : ℕ) : ℕ := 19917514+6115295232*t
def A (t : ℕ) : ℕ := 4201354+1289945088*t
def C (t : ℕ) : ℕ := 6302026+1934917632*t

def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)

private theorem iterStep {n x y z : ℕ}
    (h : collatzStep x = y) (h' : collatzStep^[n] y = z) :
    collatzStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply,h,h']

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    {n x y : ℕ} (h : collatzStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans ih

theorem ba_left (t : ℕ) :
    collatzStep^[11] (19917514+6115295232*t) = 787754+241864704*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (19917514+6115295232*t) = 9958757+3057647616*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (9958757+3057647616*t) = 14938136+4586471424*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (14938136+4586471424*t) = 7469068+2293235712*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7469068+2293235712*t) = 3734534+1146617856*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3734534+1146617856*t) = 1867267+573308928*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1867267+573308928*t) = 2800901+859963392*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2800901+859963392*t) = 4201352+1289945088*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4201352+1289945088*t) = 2100676+644972544*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2100676+644972544*t) = 1050338+322486272*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1050338+322486272*t) = 525169+161243136*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (525169+161243136*t) = 787754+241864704*t) (rfl)))))))))))

theorem ba_right (t : ℕ) :
    collatzStep^[4] (4201354+1289945088*t) = 787754+241864704*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4201354+1289945088*t) = 2100677+644972544*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2100677+644972544*t) = 3151016+967458816*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3151016+967458816*t) = 1575508+483729408*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1575508+483729408*t) = 787754+241864704*t) (rfl))))

theorem ac_left (t : ℕ) :
    collatzStep^[13] (37812185+11609505792*t) = 1121627+344373768*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (37812185+11609505792*t) = 56718278+17414258688*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (56718278+17414258688*t) = 28359139+8707129344*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (28359139+8707129344*t) = 42538709+13060694016*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (42538709+13060694016*t) = 63808064+19591041024*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (63808064+19591041024*t) = 31904032+9795520512*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (31904032+9795520512*t) = 15952016+4897760256*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (15952016+4897760256*t) = 7976008+2448880128*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (7976008+2448880128*t) = 3988004+1224440064*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3988004+1224440064*t) = 1994002+612220032*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1994002+612220032*t) = 997001+306110016*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (997001+306110016*t) = 1495502+459165024*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1495502+459165024*t) = 747751+229582512*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (747751+229582512*t) = 1121627+344373768*t) (rfl)))))))))))))

theorem ac_right (t : ℕ) :
    collatzStep^[12] (6302026+1934917632*t) = 1121627+344373768*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (6302026+1934917632*t) = 3151013+967458816*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (3151013+967458816*t) = 4726520+1451188224*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4726520+1451188224*t) = 2363260+725594112*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2363260+725594112*t) = 1181630+362797056*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1181630+362797056*t) = 590815+181398528*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (590815+181398528*t) = 886223+272097792*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (886223+272097792*t) = 1329335+408146688*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1329335+408146688*t) = 1994003+612220032*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (1994003+612220032*t) = 2991005+918330048*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2991005+918330048*t) = 4486508+1377495072*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (4486508+1377495072*t) = 2243254+688747536*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (2243254+688747536*t) = 1121627+344373768*t) (rfl))))))))))))

theorem cb_left (t : ℕ) :
    collatzStep^[3] (56718233+17414258688*t) = 63808013+19591041024*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (56718233+17414258688*t) = 85077350+26121388032*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (85077350+26121388032*t) = 42538675+13060694016*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (42538675+13060694016*t) = 63808013+19591041024*t) (rfl)))

theorem cb_right (t : ℕ) :
    collatzStep^[11] (179257625+55037657088*t) = 63808013+19591041024*t :=
    iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (179257625+55037657088*t) = 268886438+82556485632*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (268886438+82556485632*t) = 134443219+41278242816*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (134443219+41278242816*t) = 201664829+61917364224*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (201664829+61917364224*t) = 302497244+92876046336*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (302497244+92876046336*t) = 151248622+46438023168*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (151248622+46438023168*t) = 75624311+23219011584*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (75624311+23219011584*t) = 113436467+34828517376*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (113436467+34828517376*t) = 170154701+52242776064*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (170154701+52242776064*t) = 255232052+78364164096*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (255232052+78364164096*t) = 127616026+39182082048*t)
    (iterStep (by unfold collatzStep; split_ifs <;> omega :
      collatzStep (127616026+39182082048*t) = 63808013+19591041024*t) (rfl)))))))))))

theorem gate_order (t : ℕ) : 0<A t ∧ A t<C t ∧ C t<B t := by
  unfold A B C
  omega

theorem two_gate_bridge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (t : ℕ) (qa : Q P (A t)) (qc : Q P (C t)) : Q P (B t) := by
  have ab : P (B t) ↔ P (A t) :=
    (label hp (ba_left t)).trans (label hp (ba_right t)).symm
  have ac : P (9*A t-1) ↔ P (C t) := by
    unfold A C
    rw [show 9*(4201354+1289945088*t)-1=37812185+11609505792*t by omega]
    exact (label hp (ac_left t)).trans (label hp (ac_right t)).symm
  have cb : P (9*C t-1) ↔ P (9*B t-1) := by
    unfold C B
    rw [show 9*(6302026+1934917632*t)-1=56718233+17414258688*t by omega,
      show 9*(19917514+6115295232*t)-1=179257625+55037657088*t by omega]
    exact (label hp (cb_left t)).trans (label hp (cb_right t)).symm
  exact ab.trans (qa.trans (ac.trans (qc.trans cb)))

/-- Rank-paid bridge with explicit sparse hypotheses. -/
theorem bridge_of_below {S : ℕ → Prop} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ)
    (ha : S (A t)) (hc : S (C t))
    (below : ∀ x, 0<x → S x → x<B t → Q P x) : Q P (B t) := by
  obtain ⟨pa,ac,cb⟩ := gate_order t
  exact two_gate_bridge hp t (below _ pa ha (ac.trans cb))
    (below _ (pa.trans ac) hc cb)

/-- Parent/source coordinates of canonical rows 35, 87, 88. -/
theorem row_coordinates (t : ℕ) :
    A t=662410+589824*(6+2187*t) ∧
    C t=1578106+944784*(5+2048*t) ∧
    B t=4987594+2985984*(5+2048*t) ∧
    46575+41472*(6+2187*t)=295407+90699264*t ∧
    138543+82944*(5+2048*t)=553263+169869312*t := by
  unfold A B C
  omega

/-- The exact point witness has two surviving sources, not three independent
obligations: rows 87 and 88 share their source. -/
theorem base_survival :
    (∀ i ≤ Nat.size 295407, 295407 ≤ collatzStep^[i] 295407) ∧
    (∀ i ≤ Nat.size 553263, 553263 ≤ collatzStep^[i] 553263) := by
  constructor
  · intro i hi
    have h : i ≤ 19 := by
      have e : Nat.size 295407 = 19 := by decide
      omega
    interval_cases i <;> decide
  · intro i hi
    have h : i ≤ 20 := by
      have e : Nat.size 553263 = 20 := by decide
      omega
    interval_cases i <;> decide

end Collatz.PrincipiaPaidGates

#print axioms Collatz.PrincipiaPaidGates.two_gate_bridge
#print axioms Collatz.PrincipiaPaidGates.bridge_of_below
#print axioms Collatz.PrincipiaPaidGates.row_coordinates
#print axioms Collatz.PrincipiaPaidGates.base_survival
