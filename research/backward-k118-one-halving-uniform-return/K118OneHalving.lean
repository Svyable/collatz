import Lean

namespace CollatzK118

/- Kill job 118. Family F (one-halving, 3 ^ (r+1) ∣ n, u minimal):
    n = 2 ^ r * u - 1, 3 ^ r * u ≡ 3 (mod 4), r ≥ 2.
    Members r = 2..6: n = 27, 1863, 5103, 40095, 63423;
    D(n) = 59, 11, 13, 17, 18 (all > r); R_p(n) = ∞ at all five
    (no m < n reaches p, proved by exhaustive forward orbits in
    `k118_replay.py`, not here). This file certifies the general
    two-run lemmas, the seed valuations, the r = 2 tables, the r = 3
    k = 1 rows, and the conditional jump lemmas. The j(t) values for
    t beyond the rows shown and the D(n) / R_p(n) = ∞ facts are
    certified by the exact replay `k118_replay.py`, not here:
    2 ^ j(t) at large t is far too large to evaluate as a Lean literal.
    The debt-lemma lower bound D(n) > r is a written proof (ATLAS-DEPTH
    PIN) in the README, not Lean. -/

/-- Lemma A (uniform bound on t), as in K16: a winning two-run word
    forces 2 ^ t <= n. Legality is `3 ^ t ∣ 2 ^ j * q + 1`; winning, in
    integer form, is `2 ^ t * (2 ^ j * q + 1) <= n * 3 ^ t`. -/
theorem two_run_t_bound {q n t j : Nat}
    (hpos : 0 < 2 ^ j * q + 1) (hdvd : 3 ^ t ∣ 2 ^ j * q + 1)
    (hwin : 2 ^ t * (2 ^ j * q + 1) ≤ n * 3 ^ t) : 2 ^ t ≤ n := by
  have h3 : 3 ^ t ≤ 2 ^ j * q + 1 := Nat.le_of_dvd hpos hdvd
  have h4 : 2 ^ t * 3 ^ t ≤ n * 3 ^ t :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) h3) hwin
  have h3pos : 0 < 3 ^ t := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right h4 h3pos

/-- Lemma B (uniform bound on the least legal j), as in K16:
    `3 ^ t ≤ 2 ^ j * (q + 1)`. -/
theorem least_j_bound {q t j : Nat}
    (hpos : 0 < 2 ^ j * q + 1) (hdvd : 3 ^ t ∣ 2 ^ j * q + 1) :
    3 ^ t ≤ 2 ^ j * (q + 1) := by
  have h3 : 3 ^ t ≤ 2 ^ j * q + 1 := Nat.le_of_dvd hpos hdvd
  have h1 : (1 : Nat) ≤ 2 ^ j := Nat.one_le_two_pow
  calc 3 ^ t ≤ 2 ^ j * q + 1 := h3
    _ ≤ 2 ^ j * q + 2 ^ j := Nat.add_le_add_left h1 _
    _ = 2 ^ j * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]

/-- Sterile seeds: if 3 ∣ q, no two-run word is legal at any t ≥ 1,
    since 2 ^ j * q + 1 ≡ 1 (mod 3) can never be 0 mod 3 ^ t. -/
theorem sterile {q j t : Nat} (hq : q % 3 = 0) (ht : 1 ≤ t) :
    (2 ^ j * q + 1) % 3 ^ t ≠ 0 := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hq
  have h0 : (2 ^ j * q) % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨2 ^ j * c, by rw [hc]; ac_rfl⟩
  have h1 : (2 ^ j * q + 1) % 3 = 1 := by omega
  have h3pow : ∀ s : Nat, 1 ≤ s → 3 ∣ 3 ^ s := by
    intro s hs
    cases s with
    | zero => exact absurd hs (by decide)
    | succ k => exact ⟨3 ^ k, by show 3 ^ k * 3 = 3 * 3 ^ k; exact Nat.mul_comm _ _⟩
  intro hcontra
  have hdvd : 3 ^ t ∣ 2 ^ j * q + 1 := Nat.dvd_of_mod_eq_zero hcontra
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨b, hb⟩ := h3pow t ht
  have h3dvd : 3 ∣ 2 ^ j * q + 1 := ⟨a * b, by rw [ha, hb]; ac_rfl⟩
  have h0' : (2 ^ j * q + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
  omega

/-- Seed valuations, family F. s_1 + 1 = 2 * 3 ^ r * u, so v_3(s_1 + 1) = r
    (3 ∤ u in the family); s_3 + 1 is coprime to 3; s_2 is sterile. -/
-- r = 2, u = 7: s_1 = 125, s_2 = 501, s_3 = 2005
example : 125 + 1 = 2 * 3 ^ 2 * 7 := by decide
example : (2005 + 1) % 3 = 2 := by decide
example : 501 % 3 = 0 := by decide
-- r = 3, u = 233: s_1 = 12581, s_2 = 50325, s_3 = 201301
example : 12581 + 1 = 2 * 3 ^ 3 * 233 := by decide
example : (201301 + 1) % 3 = 2 := by decide
example : 50325 % 3 = 0 := by decide
-- r = 4, u = 319: s_1 = 51677, s_2 = 206709, s_3 = 826837
example : 51677 + 1 = 2 * 3 ^ 4 * 319 := by decide
example : (826837 + 1) % 3 = 2 := by decide
example : 206709 % 3 = 0 := by decide

/-- Conditional jump lemma, seed s_1 = 125 (r = 2): once j ≥ 12 = j(3)
    the endpoint exceeds n = 27 for every t in [3, 4]. No huge literal
    is evaluated: 27 * 3 ^ 4 < 2 ^ 12. -/
theorem jump_endpoint_s1 {t j : Nat} (htlo : 3 ≤ t) (hthi : t ≤ 4)
    (hj : 12 ≤ j) :
    27 * 3 ^ t < 2 ^ t * (2 ^ j * 125 + 1) := by
  have h12 : 27 * 3 ^ 4 < 2 ^ 12 := by decide
  have hle1 : 27 * 3 ^ t ≤ 27 * 3 ^ 4 :=
    Nat.mul_le_mul (Nat.le_refl _) (Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 3) hthi)
  have hbig : 2 ^ 12 ≤ 2 ^ (t + j) :=
    Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 2) (by omega)
  have hle2 : 2 ^ t * 2 ^ j ≤ 2 ^ t * (2 ^ j * 125 + 1) := by
    apply Nat.mul_le_mul (Nat.le_refl _)
    have e1 : 2 ^ j * 1 ≤ 2 ^ j * 125 :=
      Nat.mul_le_mul (Nat.le_refl _) (by decide)
    rw [Nat.mul_one] at e1
    exact Nat.le_trans e1 (Nat.le_add_right _ _)
  calc 27 * 3 ^ t ≤ 27 * 3 ^ 4 := hle1
    _ < 2 ^ 12 := h12
    _ ≤ 2 ^ (t + j) := hbig
    _ = 2 ^ t * 2 ^ j := Nat.pow_add 2 t j
    _ ≤ 2 ^ t * (2 ^ j * 125 + 1) := hle2

/-- Conditional jump lemma, seed s_3 = 2005 (r = 2): once j ≥ 11 = j(3)
    the endpoint exceeds n = 27 for every t in [3, 4]. -/
theorem jump_endpoint_s3 {t j : Nat} (htlo : 3 ≤ t) (hthi : t ≤ 4)
    (hj : 11 ≤ j) :
    27 * 3 ^ t < 2 ^ t * (2 ^ j * 2005 + 1) := by
  have h12 : 27 * 3 ^ 4 < 2 ^ 12 := by decide
  have hle1 : 27 * 3 ^ t ≤ 27 * 3 ^ 4 :=
    Nat.mul_le_mul (Nat.le_refl _) (Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 3) hthi)
  have hbig : 2 ^ 12 ≤ 2 ^ (t + j) :=
    Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 2) (by omega)
  have hle2 : 2 ^ t * 2 ^ j ≤ 2 ^ t * (2 ^ j * 2005 + 1) := by
    apply Nat.mul_le_mul (Nat.le_refl _)
    have e1 : 2 ^ j * 1 ≤ 2 ^ j * 2005 :=
      Nat.mul_le_mul (Nat.le_refl _) (by decide)
    rw [Nat.mul_one] at e1
    exact Nat.le_trans e1 (Nat.le_add_right _ _)
  calc 27 * 3 ^ t ≤ 27 * 3 ^ 4 := hle1
    _ < 2 ^ 12 := h12
    _ ≤ 2 ^ (t + j) := hbig
    _ = 2 ^ t * 2 ^ j := Nat.pow_add 2 t j
    _ ≤ 2 ^ t * (2 ^ j * 2005 + 1) := hle2

#print axioms two_run_t_bound
#print axioms least_j_bound
#print axioms sterile
#print axioms jump_endpoint_s1
#print axioms jump_endpoint_s3


/-- r = 2, n = 27, seed s_1 = 125: t = 1..4 (Lemma A: t ≤ 4). -/

-- t = 1, j(t) = 0, m(t) = 83
example : (2 ^ 0 * 125 + 1) % 3 ^ 1 = 0 ∧
    3 ^ 1 * (83 + 1) = 2 ^ 1 * (2 ^ 0 * 125 + 1) ∧
    83 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 0, (2 ^ j' * 125 + 1) % 3 ^ 1 ≠ 0 := by decide

-- t = 2, j(t) = 0, m(t) = 55 = 2n + 1 (closest approach)
example : (2 ^ 0 * 125 + 1) % 3 ^ 2 = 0 ∧
    3 ^ 2 * (55 + 1) = 2 ^ 2 * (2 ^ 0 * 125 + 1) ∧
    55 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 0, (2 ^ j' * 125 + 1) % 3 ^ 2 ≠ 0 := by decide

-- t = 3, j(t) = 12 (jump), m(t) = 151703
example : (2 ^ 12 * 125 + 1) % 3 ^ 3 = 0 ∧
    3 ^ 3 * (151703 + 1) = 2 ^ 3 * (2 ^ 12 * 125 + 1) ∧
    151703 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 12, (2 ^ j' * 125 + 1) % 3 ^ 3 ≠ 0 := by decide

-- t = 4, j(t) = 12, m(t) = 101135
example : (2 ^ 12 * 125 + 1) % 3 ^ 4 = 0 ∧
    3 ^ 4 * (101135 + 1) = 2 ^ 4 * (2 ^ 12 * 125 + 1) ∧
    101135 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 12, (2 ^ j' * 125 + 1) % 3 ^ 4 ≠ 0 := by decide

/-- r = 2, n = 27, seed s_3 = 2005: t = 1..4. -/

-- t = 1, j(t) = 1, m(t) = 2673
example : (2 ^ 1 * 2005 + 1) % 3 ^ 1 = 0 ∧
    3 ^ 1 * (2673 + 1) = 2 ^ 1 * (2 ^ 1 * 2005 + 1) ∧
    2673 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 1, (2 ^ j' * 2005 + 1) % 3 ^ 1 ≠ 0 := by decide

-- t = 2, j(t) = 5, m(t) = 28515
example : (2 ^ 5 * 2005 + 1) % 3 ^ 2 = 0 ∧
    3 ^ 2 * (28515 + 1) = 2 ^ 2 * (2 ^ 5 * 2005 + 1) ∧
    28515 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 5, (2 ^ j' * 2005 + 1) % 3 ^ 2 ≠ 0 := by decide

-- t = 3, j(t) = 11, m(t) = 1216663
example : (2 ^ 11 * 2005 + 1) % 3 ^ 3 = 0 ∧
    3 ^ 3 * (1216663 + 1) = 2 ^ 3 * (2 ^ 11 * 2005 + 1) ∧
    1216663 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 11, (2 ^ j' * 2005 + 1) % 3 ^ 3 ≠ 0 := by decide

-- t = 4, j(t) = 29, m(t) = 212627393295
example : (2 ^ 29 * 2005 + 1) % 3 ^ 4 = 0 ∧
    3 ^ 4 * (212627393295 + 1) = 2 ^ 4 * (2 ^ 29 * 2005 + 1) ∧
    212627393295 > 27 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 29, (2 ^ j' * 2005 + 1) % 3 ^ 4 ≠ 0 := by decide

/-- r = 3, n = 1863, seed s_1 = 12581: t = 1..5 (j(t) = 0, 0, 0, 18, 18). -/

-- t = 1, j(t) = 0, m(t) = 8387
example : (2 ^ 0 * 12581 + 1) % 3 ^ 1 = 0 ∧
    3 ^ 1 * (8387 + 1) = 2 ^ 1 * (2 ^ 0 * 12581 + 1) ∧
    8387 > 1863 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 0, (2 ^ j' * 12581 + 1) % 3 ^ 1 ≠ 0 := by decide

-- t = 2, j(t) = 0, m(t) = 5591
example : (2 ^ 0 * 12581 + 1) % 3 ^ 2 = 0 ∧
    3 ^ 2 * (5591 + 1) = 2 ^ 2 * (2 ^ 0 * 12581 + 1) ∧
    5591 > 1863 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 0, (2 ^ j' * 12581 + 1) % 3 ^ 2 ≠ 0 := by decide

-- t = 3, j(t) = 0, m(t) = 3727 = 2n + 1 (closest approach)
example : (2 ^ 0 * 12581 + 1) % 3 ^ 3 = 0 ∧
    3 ^ 3 * (3727 + 1) = 2 ^ 3 * (2 ^ 0 * 12581 + 1) ∧
    3727 > 1863 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 0, (2 ^ j' * 12581 + 1) % 3 ^ 3 ≠ 0 := by decide

-- t = 4, j(t) = 18 (jump), m(t) = 651463439
example : (2 ^ 18 * 12581 + 1) % 3 ^ 4 = 0 ∧
    3 ^ 4 * (651463439 + 1) = 2 ^ 4 * (2 ^ 18 * 12581 + 1) ∧
    651463439 > 1863 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 18, (2 ^ j' * 12581 + 1) % 3 ^ 4 ≠ 0 := by decide

-- t = 5, j(t) = 18, m(t) = 434308959
example : (2 ^ 18 * 12581 + 1) % 3 ^ 5 = 0 ∧
    3 ^ 5 * (434308959 + 1) = 2 ^ 5 * (2 ^ 18 * 12581 + 1) ∧
    434308959 > 1863 := by
  exact ⟨by decide, by decide, by decide⟩
example : ∀ j' < 18, (2 ^ j' * 12581 + 1) % 3 ^ 5 ≠ 0 := by decide

end CollatzK118
