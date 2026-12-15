import Collatz.Engine

/-! Row 41 of the immutable Principia request table. The kernel-checkable
core is stated against an explicit paid-label wallet; the upstream adapter
is a separate theorem at the pinned external source. -/
namespace Collatz.Row41RankEscape

def source (t : ℕ) : ℕ := 68607 + 41472*t
def parent (t : ℕ) : ℕ := 975754 + 589824*t

private theorem stepEq {x y : ℕ}
    (h : (x % 2 = 0 ∧ 2*y = x) ∨ (x % 2 = 1 ∧ 2*y = 3*x+1)) :
    collatzStep x = y := by
  unfold collatzStep
  split_ifs <;> omega

private theorem iterStep {n x y z : ℕ} (h : collatzStep x = y)
    (h' : collatzStep^[n] y = z) : collatzStep^[n+1] x = z := by
  rw [Function.iterate_succ_apply, h, h']

private theorem iterLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (collatzStep n))
    (a x : ℕ) : P x ↔ P (collatzStep^[a] x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private theorem left_raw (t : ℕ) :
    collatzStep^[6] (975754 + 589824 * t) = (137216 + 82944 * t) :=
  (iterStep (stepEq (y := (487877 + 294912 * t)) (by omega))
    (iterStep (stepEq (y := (731816 + 442368 * t)) (by omega))
    (iterStep (stepEq (y := (365908 + 221184 * t)) (by omega))
    (iterStep (stepEq (y := (182954 + 110592 * t)) (by omega))
    (iterStep (stepEq (y := (91477 + 55296 * t)) (by omega))
    (iterStep (stepEq (y := (137216 + 82944 * t)) (by omega))
    (rfl)))))))

private theorem right_raw (t : ℕ) :
    collatzStep^[10] (8781785 + 5308416 * t) = (231551 + 139968 * t) :=
  (iterStep (stepEq (y := (13172678 + 7962624 * t)) (by omega))
    (iterStep (stepEq (y := (6586339 + 3981312 * t)) (by omega))
    (iterStep (stepEq (y := (9879509 + 5971968 * t)) (by omega))
    (iterStep (stepEq (y := (14819264 + 8957952 * t)) (by omega))
    (iterStep (stepEq (y := (7409632 + 4478976 * t)) (by omega))
    (iterStep (stepEq (y := (3704816 + 2239488 * t)) (by omega))
    (iterStep (stepEq (y := (1852408 + 1119744 * t)) (by omega))
    (iterStep (stepEq (y := (926204 + 559872 * t)) (by omega))
    (iterStep (stepEq (y := (463102 + 279936 * t)) (by omega))
    (iterStep (stepEq (y := (231551 + 139968 * t)) (by omega))
    (rfl)))))))))))

private theorem source_raw (t : ℕ) :
    collatzStep^[3] (68607 + 41472 * t) = (231551 + 139968 * t) :=
  (iterStep (stepEq (y := (102911 + 62208 * t)) (by omega))
    (iterStep (stepEq (y := (154367 + 93312 * t)) (by omega))
    (iterStep (stepEq (y := (231551 + 139968 * t)) (by omega))
    (rfl))))

theorem row_relation (t : ℕ) : 9*parent t = 90+128*source t := by
  unfold parent source
  omega

theorem left_iter (t : ℕ) : collatzStep^[6] (parent t) = 2*(source t+1) := by
  unfold parent source
  rw [left_raw]
  omega

theorem right_iter (t : ℕ) :
    collatzStep^[10] (9*parent t-1) = collatzStep^[3] (source t) := by
  unfold parent source
  rw [show 9*(975754+589824*t)-1 = 8781785+5308416*t by omega,
      right_raw, source_raw]

theorem profile_iff_adjacent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t : ℕ) :
    (P (parent t) ↔ P (9*parent t-1)) ↔
      (P (source t+1) ↔ P (source t)) := by
  have l := iterLabel hp 6 (parent t)
  rw [left_iter] at l
  have hl := hp (2*(source t+1))
  have he : collatzStep (2*(source t+1)) = source t+1 := stepEq (by omega)
  rw [he] at hl
  have r := iterLabel hp 10 (9*parent t-1)
  rw [right_iter] at r
  exact iff_congr (l.trans hl) (r.trans (iterLabel hp 3 (source t)).symm)

/-- All-odd affine climb: no assumption about later orbit behavior. -/
theorem odd_run (a v : ℕ) (hv : 0 < v) :
    collatzStep^[a] (2^a*v-1) = 3^a*v-1 := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    have h : 0 < 2^a*v := by positivity
    have e : 2^(a+1)*v = 2*(2^a*v) := by rw [pow_succ]; ring
    have e' : 2^a*(3*v) = 3*(2^a*v) := by ring
    have s : collatzStep (2^(a+1)*v-1) = 2^a*(3*v)-1 := by
      rw [e, e']
      apply stepEq
      omega
    rw [Function.iterate_succ_apply, s, ih (3*v) (by omega)]
    rw [show 3^(a+1)*v = 3^a*(3*v) by rw [pow_succ]; ring]

theorem even_run (a v : ℕ) : collatzStep^[a] (2^a*v) = v := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : 2^(a+1)*v = 2*(2^a*v) := by rw [pow_succ]; ring
    have s : collatzStep (2^(a+1)*v) = 2^a*v := by
      rw [e]
      apply stepEq
      omega
    rw [Function.iterate_succ_apply, s, ih]

/-- PP-0008 g>=2 companion comparison, reconstructed via the common endpoint.
Here r=a+1, and 3^a*u = 3 mod 4 is equivalent to 3^r*u = 1 mod 4. -/
theorem companion_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (a u : ℕ) (hu : 0<u)
    (hmod : (3^a*u)%4=3) :
    P (2^(a+1)*u-1) ↔ P (2^a*u-1) := by
  let x := 3^a*u
  have hx : x%4=3 := hmod
  have l := iterLabel hp (a+1) (2^(a+1)*u-1)
  rw [odd_run (a+1) u hu, show 3^(a+1)*u = 3*x by
    dsimp [x]; rw [pow_succ]; ring] at l
  have r := iterLabel hp a (2^a*u-1)
  rw [odd_run a u hu] at r
  change P (2^a*u-1) ↔ P (x-1) at r
  have l1 : collatzStep (3*x-1) = (3*x-1)/2 := stepEq (by omega)
  have l2 : collatzStep ((3*x-1)/2) = (3*x-1)/4 := stepEq (by omega)
  have r1 : collatzStep (x-1) = (x-1)/2 := stepEq (by omega)
  have r2 : collatzStep ((x-1)/2) = (3*x-1)/4 := stepEq (by omega)
  have ll := iterLabel hp 2 (3*x-1)
  have rr := iterLabel hp 2 (x-1)
  change P (3*x-1) ↔ P (collatzStep (collatzStep (3*x-1))) at ll
  change P (x-1) ↔ P (collatzStep (collatzStep (x-1))) at rr
  rw [l1,l2] at ll
  rw [r1,r2] at rr
  exact (l.trans ll).trans (r.trans rr).symm

/-- Inverse contraction: an arbitrarily long all-odd preimage of n-1,
then a halving to the smaller companion. -/
theorem inverse_ladder (j v : ℕ) (hv : 0<v) (he : (3^j*v-1)%2=0) :
    collatzStep^[j+1] (2^j*v-1) = (3^j*v-1)/2 := by
  rw [Function.iterate_succ_apply', odd_run j v hv]
  apply stepEq
  omega

theorem wallet_low (t u : ℕ) (hu : 0<u) (h : 16384*u ≤ source t+1) :
    196609*u ≤ parent t := by
  have hrel := row_relation t
  omega

theorem wallet_inverse (t v : ℕ) (hn : source t = 3^24*v) :
    196609*(2^24*v-1) ≤ parent t := by
  have hrel := row_relation t
  have hc : 9*196609*2^24 ≤ 128*3^24 := by decide
  have hm := Nat.mul_le_mul_right v hc
  norm_num at hm hn
  omega

/-- General rank-paid escape at every row-41 point satisfying the stated
dyadic climb and ternary divisibility gates. The wallet is the original B. -/
theorem row41_escape {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (collatzStep n)) (t a u v : ℕ)
    (hu : 0<u) (hv : 0<v)
    (hn : source t = 2^(a+1)*u-1)
    (hmod : (3^a*u)%4=3)
    (hsize : 16384*u ≤ source t+1)
    (hternary : source t = 3^24*v)
    (paid : ∀ z, 0<z → 196609*z ≤ parent t → (P z ↔ P 1)) :
    P (parent t) ↔ P (9*parent t-1) := by
  have hpow : 0 < 2^(a+1)*u := by positivity
  have hfactor : 2^(a+1)*u = 2*(2^a*u) := by rw [pow_succ]; ring
  have hnext : source t+1 = 2^(a+1)*u := by omega
  have hhalf : (source t-1)/2 = 2^a*u-1 := by omega
  have hodd : (source t-1)%2=0 := by unfold source; omega
  have hypos : 0 < 2^24*v-1 := by norm_num; omega
  have hymeet := inverse_ladder 24 v hv (by rw [← hternary]; exact hodd)
  rw [← hternary, hhalf] at hymeet
  have yl := iterLabel hp 25 (2^24*v-1)
  rw [hymeet] at yl
  have nl := companion_label hp a u hu hmod
  rw [← hn] at nl
  have ul := iterLabel hp (a+1) (2^(a+1)*u)
  rw [even_run, ← hnext] at ul
  have lp := ul.trans (paid u hu (wallet_low t u hu hsize))
  have rp := nl.trans (yl.symm.trans (paid _ hypos (wallet_inverse t v hternary)))
  exact (profile_iff_adjacent hp t).mpr (lp.trans rp.symm)

#print axioms row_relation
#print axioms profile_iff_adjacent
#print axioms odd_run
#print axioms even_run
#print axioms companion_label
#print axioms inverse_ladder
#print axioms wallet_low
#print axioms wallet_inverse
#print axioms row41_escape
end Collatz.Row41RankEscape
