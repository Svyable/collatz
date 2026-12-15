import Lean
namespace CollatzFreshBranch
def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
 | 0,n => n
 | k+1,n => iter k (step n)

theorem carry_detour (q : Nat) :
    0 < 42631167+67108864*q ∧
    42631167+67108864*q < 48614395+76527504*q ∧
    iter 4 (48614395+76527504*q) = iter 26 (42631167+67108864*q) := by
  have a0 : step (48614395+76527504*q) = 72921593+114791256*q := by
    unfold step
    split <;> omega
  have a1 : step (72921593+114791256*q) = 109382390+172186884*q := by
    unfold step
    split <;> omega
  have a2 : step (109382390+172186884*q) = 54691195+86093442*q := by
    unfold step
    split <;> omega
  have a3 : step (54691195+86093442*q) = 82036793+129140163*q := by
    unfold step
    split <;> omega
  have b0 : step (42631167+67108864*q) = 63946751+100663296*q := by
    unfold step
    split <;> omega
  have b1 : step (63946751+100663296*q) = 95920127+150994944*q := by
    unfold step
    split <;> omega
  have b2 : step (95920127+150994944*q) = 143880191+226492416*q := by
    unfold step
    split <;> omega
  have b3 : step (143880191+226492416*q) = 215820287+339738624*q := by
    unfold step
    split <;> omega
  have b4 : step (215820287+339738624*q) = 323730431+509607936*q := by
    unfold step
    split <;> omega
  have b5 : step (323730431+509607936*q) = 485595647+764411904*q := by
    unfold step
    split <;> omega
  have b6 : step (485595647+764411904*q) = 728393471+1146617856*q := by
    unfold step
    split <;> omega
  have b7 : step (728393471+1146617856*q) = 1092590207+1719926784*q := by
    unfold step
    split <;> omega
  have b8 : step (1092590207+1719926784*q) = 1638885311+2579890176*q := by
    unfold step
    split <;> omega
  have b9 : step (1638885311+2579890176*q) = 2458327967+3869835264*q := by
    unfold step
    split <;> omega
  have b10 : step (2458327967+3869835264*q) = 3687491951+5804752896*q := by
    unfold step
    split <;> omega
  have b11 : step (3687491951+5804752896*q) = 5531237927+8707129344*q := by
    unfold step
    split <;> omega
  have b12 : step (5531237927+8707129344*q) = 8296856891+13060694016*q := by
    unfold step
    split <;> omega
  have b13 : step (8296856891+13060694016*q) = 12445285337+19591041024*q := by
    unfold step
    split <;> omega
  have b14 : step (12445285337+19591041024*q) = 18667928006+29386561536*q := by
    unfold step
    split <;> omega
  have b15 : step (18667928006+29386561536*q) = 9333964003+14693280768*q := by
    unfold step
    split <;> omega
  have b16 : step (9333964003+14693280768*q) = 14000946005+22039921152*q := by
    unfold step
    split <;> omega
  have b17 : step (14000946005+22039921152*q) = 21001419008+33059881728*q := by
    unfold step
    split <;> omega
  have b18 : step (21001419008+33059881728*q) = 10500709504+16529940864*q := by
    unfold step
    split <;> omega
  have b19 : step (10500709504+16529940864*q) = 5250354752+8264970432*q := by
    unfold step
    split <;> omega
  have b20 : step (5250354752+8264970432*q) = 2625177376+4132485216*q := by
    unfold step
    split <;> omega
  have b21 : step (2625177376+4132485216*q) = 1312588688+2066242608*q := by
    unfold step
    split <;> omega
  have b22 : step (1312588688+2066242608*q) = 656294344+1033121304*q := by
    unfold step
    split <;> omega
  have b23 : step (656294344+1033121304*q) = 328147172+516560652*q := by
    unfold step
    split <;> omega
  have b24 : step (328147172+516560652*q) = 164073586+258280326*q := by
    unfold step
    split <;> omega
  have b25 : step (164073586+258280326*q) = 82036793+129140163*q := by
    unfold step
    split <;> omega
  simp only [iter, a0, a1, a2, a3, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25]
  exact ⟨by omega, by omega, trivial⟩

/-- Shifted affine numerator update under a doubling. -/
theorem even_debt (D x Q C : Int) (h : D*(x+1)=Q-C) :
    D*(2*x+1)=2*Q-(2*C+D) := by
  have he : D*(2*x+1)=2*(D*(x+1))-D := by
    rw [show 2*x+1=2*(x+1)-1 by omega, Int.mul_sub, Int.mul_one]
    ac_rfl
  omega

/-- Shifted affine numerator update under an odd inverse. -/
theorem odd_debt (D x y Q C : Int) (hx : D*(x+1)=Q-C)
    (hy : 3*(y+1)=2*(x+1)) : (3*D)*(y+1)=2*Q-2*C := by
  calc
    (3*D)*(y+1) = D*(3*(y+1)) := by ac_rfl
    _ = 2*(D*(x+1)) := by rw [hy]; ac_rfl
    _ = _ := by omega

#print axioms even_debt
#print axioms odd_debt
#print axioms carry_detour
end CollatzFreshBranch
