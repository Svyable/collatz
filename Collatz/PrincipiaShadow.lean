import Collatz.Engine

/-! No uniform bounded direct-coalescence certificate for the one-family
profile or its adjacent subfamily. Negative orbits are represented by
their natural magnitudes; the theorem concerns positive natural starts.
This is an obstruction to a proof strategy, NOT a counterexample to Collatz.
Candidate formalization; certification requires CI. -/

namespace Collatz.PrincipiaShadow

def minusStep (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else (3 * m - 1) / 2

theorem shadow_step {x m q : ℕ} (h : x + m = 2 * q) :
    collatzStep x + minusStep m = if x % 2 = 0 then q else 3 * q := by
  unfold collatzStep minusStep
  split_ifs <;> omega

/-- Each shortcut step consumes at most one bit of the congruence
between a positive orbit and the negative of its shadow. -/
theorem shadow_iter (t d x m q : ℕ)
    (h : x + m = 2 ^ (t + d) * q) :
    ∃ r : ℕ, collatzStep^[t] x + minusStep^[t] m = 2 ^ d * r := by
  induction t generalizing x m q with
  | zero =>
    exact ⟨q, by simpa using h⟩
  | succ t ih =>
    rw [show t + 1 + d = (t + d) + 1 by omega, pow_succ] at h
    have h' : x + m = 2 * (2 ^ (t + d) * q) := by
      rw [h]
      ring
    have hs := shadow_step h'
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    split_ifs at hs with he
    · exact ih _ _ q hs
    · apply ih _ _ (3 * q)
      rw [hs]
      ring

def liftIndex (seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 64 * liftIndex seed n + 7 * seed

theorem lift_index_eq (seed n : ℕ) :
    seed + 9 * liftIndex seed n = seed * 64 ^ n := by
  induction n with
  | zero => simp [liftIndex]
  | succ n ih =>
    simp only [liftIndex, pow_succ]
    calc
      seed + 9 * (64 * liftIndex seed n + 7 * seed) =
          64 * (seed + 9 * liftIndex seed n) := by ring
      _ = seed * (64 ^ n * 64) := by rw [ih]; ring

private theorem orbit_mem (s : Finset ℕ)
    (closed : ∀ x ∈ s, minusStep x ∈ s) {m : ℕ} (hm : m ∈ s) (t : ℕ) :
    minusStep^[t] m ∈ s := by
  induction t with
  | zero => simpa using hm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact closed _ ih

private theorem no_meet_of_shadow (N x y a b : ℕ)
    (A B : Finset ℕ) (ha : a ∈ A) (hb : b ∈ B)
    (ca : ∀ z ∈ A, minusStep z ∈ A)
    (cb : ∀ z ∈ B, minusStep z ∈ B)
    (ba : ∀ z ∈ A, z < 8192) (bb : ∀ z ∈ B, z < 8192)
    (disj : Disjoint A B)
    (hx : ∀ i ≤ N, 2 ^ (i + 13) ∣ x + a)
    (hy : ∀ j ≤ N, 2 ^ (j + 13) ∣ y + b) :
    ∀ i ≤ N, ∀ j ≤ N, collatzStep^[i] x ≠ collatzStep^[j] y := by
  intro i hi j hj eq
  obtain ⟨q, hq⟩ := hx i hi
  obtain ⟨r, hr⟩ := hy j hj
  obtain ⟨u, hu⟩ := shadow_iter i 13 x a q hq
  obtain ⟨v, hv⟩ := shadow_iter j 13 y b r hr
  have ma := orbit_mem A ca ha i
  have mb := orbit_mem B cb hb j
  have la := ba _ ma
  have lb := bb _ mb
  have ne : minusStep^[i] a ≠ minusStep^[j] b := by
    intro h
    exact (Finset.disjoint_left.mp disj ma) (h.symm ▸ mb)
  norm_num at hu hv
  omega

private theorem lift_dvd (N i : ℕ) (hi : i ≤ N) :
    2 ^ (i + 13) ∣ (64 : ℕ) ^ (N + 3) := by
  rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
  exact pow_dvd_pow 2 (by omega)

private def smallA : Finset ℕ := {6, 3, 4, 2, 1}

private theorem smallA_closed (z : ℕ) (h : z ∈ smallA) : minusStep z ∈ smallA := by
  simp only [smallA, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem smallA_bounded (z : ℕ) (h : z ∈ smallA) : z < 8192 := by
  simp only [smallA, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private def smallB : Finset ℕ := {55, 82, 41, 61, 91, 136, 68, 34, 17, 25, 37}

private theorem smallB_closed (z : ℕ) (h : z ∈ smallB) : minusStep z ∈ smallB := by
  simp only [smallB, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem smallB_bounded (z : ℕ) (h : z ∈ smallB) : z < 8192 := by
  simp only [smallB, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private def subA : Finset ℕ := {406, 203, 304, 152, 76, 38, 19, 28, 14, 7, 10, 5}

private theorem subA_closed (z : ℕ) (h : z ∈ subA) : minusStep z ∈ subA := by
  simp only [subA, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem subA_bounded (z : ℕ) (h : z ∈ subA) : z < 8192 := by
  simp only [subA, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private def subB : Finset ℕ := {3655, 5482, 2741, 4111, 6166, 3083, 4624, 2312, 1156, 578, 289, 433, 649, 973, 1459, 2188, 1094, 547, 820, 410, 205, 307, 460, 230, 115, 172, 86, 43, 64, 32, 16, 8, 4, 2, 1}

private theorem subB_closed (z : ℕ) (h : z ∈ subB) : minusStep z ∈ subB := by
  simp only [subB, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem subB_bounded (z : ℕ) (h : z ∈ subB) : z < 8192 := by
  simp only [subB, Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- For every proposed horizon N, a positive parameter has no orbit
meeting with both shortcut clocks at most N. -/
theorem profile_no_uniform_meeting (N : ℕ) :
    ∃ k : ℕ, ∀ i ≤ N, ∀ j ≤ N,
      collatzStep^[i] (10 + 144 * k) ≠ collatzStep^[j] (89 + 1296 * k) := by
  let k := liftIndex 1 (N + 3)
  have he : 1 + 9 * k = 1 * 64 ^ (N + 3) := lift_index_eq 1 (N + 3)
  have hl : (10 + 144 * k) + 6 = 16 * 64 ^ (N + 3) := by omega
  have hr : (89 + 1296 * k) + 55 = 144 * 64 ^ (N + 3) := by omega
  refine ⟨k, no_meet_of_shadow N _ _ 6 55 smallA smallB
    (by decide) (by decide) smallA_closed smallB_closed
    smallA_bounded smallB_bounded (by decide) ?_ ?_⟩
  · intro i hi
    obtain ⟨q, hq⟩ := lift_dvd N i hi
    exact ⟨16 * q, by rw [hl, hq]; ring⟩
  · intro j hj
    obtain ⟨q, hq⟩ := lift_dvd N j hj
    exact ⟨144 * q, by rw [hr, hq]; ring⟩

/-- For every proposed horizon N, a positive parameter has no orbit
meeting with both shortcut clocks at most N. -/
theorem adjacent_subfamily_no_uniform_meeting (N : ℕ) :
    ∃ k : ℕ, ∀ i ≤ N, ∀ j ≤ N,
      collatzStep^[i] (3178 + 4608 * k) ≠ collatzStep^[j] (28601 + 41472 * k) := by
  let k := liftIndex 7 (N + 3)
  have he : 7 + 9 * k = 7 * 64 ^ (N + 3) := lift_index_eq 7 (N + 3)
  have hl : (3178 + 4608 * k) + 406 = 3584 * 64 ^ (N + 3) := by omega
  have hr : (28601 + 41472 * k) + 3655 = 32256 * 64 ^ (N + 3) := by omega
  refine ⟨k, no_meet_of_shadow N _ _ 406 3655 subA subB
    (by decide) (by decide) subA_closed subB_closed
    subA_bounded subB_bounded (by decide) ?_ ?_⟩
  · intro i hi
    obtain ⟨q, hq⟩ := lift_dvd N i hi
    exact ⟨3584 * q, by rw [hl, hq]; ring⟩
  · intro j hj
    obtain ⟨q, hq⟩ := lift_dvd N j hj
    exact ⟨32256 * q, by rw [hr, hq]; ring⟩

/-- A prescribed shadow height, not merely an existential witness. -/
theorem adjacent_no_meeting_at_height (N h : ℕ) (cap : N+13 ≤ 6*h) :
    ∀ i ≤ N, ∀ j ≤ N,
      collatzStep^[i] (3178 + 4608 * liftIndex 7 h) ≠
        collatzStep^[j] (28601 + 41472 * liftIndex 7 h) := by
  have he := lift_index_eq 7 h
  have hl : (3178 + 4608 * liftIndex 7 h)+406 = 3584*64^h := by omega
  have hr : (28601 + 41472 * liftIndex 7 h)+3655 = 32256*64^h := by omega
  have dvd (i : ℕ) (hi : i ≤ N) : 2^(i+13) ∣ (64:ℕ)^h := by
    rw [show (64:ℕ)=2^6 by decide, ← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  refine no_meet_of_shadow N _ _ 406 3655 subA subB
    (by decide) (by decide) subA_closed subB_closed
    subA_bounded subB_bounded (by decide) ?_ ?_
  · intro i hi
    obtain ⟨q,hq⟩ := dvd i hi
    exact ⟨3584*q, by rw [hl,hq]; ring⟩
  · intro i hi
    obtain ⟨q,hq⟩ := dvd i hi
    exact ⟨32256*q, by rw [hr,hq]; ring⟩

end Collatz.PrincipiaShadow

#print axioms Collatz.PrincipiaShadow.shadow_iter
#print axioms Collatz.PrincipiaShadow.profile_no_uniform_meeting
#print axioms Collatz.PrincipiaShadow.adjacent_subfamily_no_uniform_meeting

#print axioms Collatz.PrincipiaShadow.adjacent_no_meeting_at_height
