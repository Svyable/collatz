import Lean
namespace CollatzFreshBranch
def step (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def iter : Nat → Nat → Nat
 | 0,n => n
 | k+1,n => iter k (step n)

theorem fixed_input_detour (q : Nat) :
    0 < 167+32768*q ∧ 167+32768*q < 239+46656*q ∧
    iter 6 (239+46656*q) = iter 15 (167+32768*q) := by
  have a0 : step (239+46656*q) = 359+69984*q := by
    unfold step
    split <;> omega
  have a1 : step (359+69984*q) = 539+104976*q := by
    unfold step
    split <;> omega
  have a2 : step (539+104976*q) = 809+157464*q := by
    unfold step
    split <;> omega
  have a3 : step (809+157464*q) = 1214+236196*q := by
    unfold step
    split <;> omega
  have a4 : step (1214+236196*q) = 607+118098*q := by
    unfold step
    split <;> omega
  have a5 : step (607+118098*q) = 911+177147*q := by
    unfold step
    split <;> omega
  have b0 : step (167+32768*q) = 251+49152*q := by
    unfold step
    split <;> omega
  have b1 : step (251+49152*q) = 377+73728*q := by
    unfold step
    split <;> omega
  have b2 : step (377+73728*q) = 566+110592*q := by
    unfold step
    split <;> omega
  have b3 : step (566+110592*q) = 283+55296*q := by
    unfold step
    split <;> omega
  have b4 : step (283+55296*q) = 425+82944*q := by
    unfold step
    split <;> omega
  have b5 : step (425+82944*q) = 638+124416*q := by
    unfold step
    split <;> omega
  have b6 : step (638+124416*q) = 319+62208*q := by
    unfold step
    split <;> omega
  have b7 : step (319+62208*q) = 479+93312*q := by
    unfold step
    split <;> omega
  have b8 : step (479+93312*q) = 719+139968*q := by
    unfold step
    split <;> omega
  have b9 : step (719+139968*q) = 1079+209952*q := by
    unfold step
    split <;> omega
  have b10 : step (1079+209952*q) = 1619+314928*q := by
    unfold step
    split <;> omega
  have b11 : step (1619+314928*q) = 2429+472392*q := by
    unfold step
    split <;> omega
  have b12 : step (2429+472392*q) = 3644+708588*q := by
    unfold step
    split <;> omega
  have b13 : step (3644+708588*q) = 1822+354294*q := by
    unfold step
    split <;> omega
  have b14 : step (1822+354294*q) = 911+177147*q := by
    unfold step
    split <;> omega
  simp only [iter, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  exact ⟨by omega, by omega, trivial⟩

#print axioms fixed_input_detour
end CollatzFreshBranch
