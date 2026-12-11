import Collatz.Engine

/-!
# Deep-seam collapse for the `z` vs `6z+1` bridge

Write `z = 2^a * u` with `u` odd and let `T` be the shortcut Collatz map
(`collatzStep`). The two arms of the bridge reduce exactly:

* `a = 2k`:   `T^a z = u` and `T^a (6z+1) = 1 + 6 * 3^k * u`;
* `a = 2k+1`: `T^a z = u` and `T^(a+1) (6z+1) = 1 + 9 * 3^k * u`.

Mechanism: the `z`-arm halves straight to `u`. The `(6z+1)`-arm shadows the
`1 ↔ 2` cycle; writing its offset from `1` as `d`, each two-step block with
`4 ∣ d` sends `d` to `3d/4`. The identity needs no mod-3 hypothesis; only the
bridge corollary is stated in the bridge class `z ≡ 2 [MOD 3]`.

Payoff: if `a ≥ 13` (i.e. `2^13 ∣ z` with `u` the odd core), both reduced
endpoints are strictly below `z`. The threshold is sharp: at `a = 12` the
second arm lands at `1 + 4374u > 4096u = z`, and at `a = 11` at
`1 + 2187u > 2048u = z`.

Sharper fixed-clock form: descent needs only clocks `1` and `14`. For every
positive `z` divisible by `2^13`, `T z = z/2` and
`T^14 (6z+1) = 1 + (6561/8192) * z < z`, and step `14` is the first time the
second arm drops below `z`, uniformly over the whole class. The longer
variable-depth collapse identifies the odd core, but is not needed to pay
both arms.

Scope: this is a positive reduction for the deep seam. It does NOT close the
affine bridge on its own: a sparse induction still has to pay the smaller
endpoints (rank payment is separate work, not claimed here). Descent below
`z` is proved; payment by the sparse induction is not.
-/

namespace Collatz.DeepSeam

private theorem step_two_mul (n : ℕ) : collatzStep (2 * n) = n := by
  unfold collatzStep
  split_ifs <;> omega

private theorem step_two_mul_add_one (n : ℕ) :
    collatzStep (2 * n + 1) = 3 * n + 2 := by
  unfold collatzStep
  split_ifs <;> omega

/-- One two-step block on the shadow arm: offset `4t` from `1` becomes `3t`. -/
private theorem two_step_offset (t : ℕ) :
    collatzStep^[2] (1 + 4 * t) = 1 + 3 * t := by
  have h1 : collatzStep (1 + 4 * t) = 2 * (3 * t + 1) := by
    have harg : 1 + 4 * t = 2 * (2 * t) + 1 := by ring
    rw [harg, step_two_mul_add_one]
    ring
  rw [Function.iterate_succ_apply, Function.iterate_one, h1, step_two_mul]
  ring

/-- `k` two-step blocks: offset `4^k * t` from `1` becomes `3^k * t`. -/
theorem offset_iterate (k t : ℕ) :
    collatzStep^[2 * k] (1 + 4 ^ k * t) = 1 + 3 ^ k * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have harg : 1 + 4 ^ (k + 1) * t = 1 + 4 * (4 ^ k * t) := by ring
    have hsteps : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [hsteps, Function.iterate_add_apply, harg, two_step_offset]
    have harg' : 1 + 3 * (4 ^ k * t) = 1 + 4 ^ k * (3 * t) := by ring
    rw [harg', ih]
    ring

/-- The `z`-arm: `a` halvings strip the full power of two. -/
theorem halve_pow (a u : ℕ) : collatzStep^[a] (2 ^ a * u) = u := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    have harg : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by ring
    rw [harg, step_two_mul, ih]

private theorem four_pow_eq (k : ℕ) : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

/-- Deep-seam collapse, even depth `a = 2k`: both arms reduce in `a` steps. -/
theorem collapse_even (k u : ℕ) :
    collatzStep^[2 * k] (2 ^ (2 * k) * u) = u ∧
      collatzStep^[2 * k] (6 * (2 ^ (2 * k) * u) + 1) = 1 + 6 * 3 ^ k * u := by
  refine ⟨halve_pow _ _, ?_⟩
  have harg : 6 * (2 ^ (2 * k) * u) + 1 = 1 + 4 ^ k * (6 * u) := by
    rw [four_pow_eq]
    ring
  rw [harg, offset_iterate]
  ring

/-- Deep-seam collapse, odd depth `a = 2k+1`: the `z`-arm reduces in `a`
steps, the `(6z+1)`-arm in `a + 1` steps. -/
theorem collapse_odd (k u : ℕ) :
    collatzStep^[2 * k + 1] (2 ^ (2 * k + 1) * u) = u ∧
      collatzStep^[(2 * k + 1) + 1] (6 * (2 ^ (2 * k + 1) * u) + 1) =
        1 + 9 * 3 ^ k * u := by
  refine ⟨halve_pow _ _, ?_⟩
  have hsteps : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
  have harg : 6 * (2 ^ (2 * k + 1) * u) + 1 = 1 + 4 ^ (k + 1) * (3 * u) := by
    have h1 : (2 : ℕ) ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by
      rw [pow_succ']
    have h2 : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := by
      rw [pow_succ']
    rw [h1, h2, four_pow_eq]
    ring
  rw [hsteps, harg, offset_iterate]
  have h3 : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := by
    rw [pow_succ']
  rw [h3]
  ring

private theorem coeff_even (k : ℕ) (hk : 7 ≤ k) : 6 * 3 ^ k + 1 < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

private theorem coeff_odd (k : ℕ) (hk : 6 ≤ k) : 9 * 3 ^ k + 1 < 2 * 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- Even depth `a = 2k ≥ 14`: both reduced endpoints are strictly below `z`. -/
theorem collapse_even_below (k u : ℕ) (hk : 7 ≤ k) (hu : u % 2 = 1) :
    u < 2 ^ (2 * k) * u ∧ 1 + 6 * 3 ^ k * u < 2 ^ (2 * k) * u := by
  have hu1 : 1 ≤ u := by omega
  have hz : 2 ^ (2 * k) * u = 4 ^ k * u := by rw [four_pow_eq]
  constructor
  · rw [hz]
    have h4 : 1 < 4 ^ k := by
      calc (1 : ℕ) < 4 ^ 7 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc u = 1 * u := by ring
    _ < 4 ^ k * u := Nat.mul_lt_mul_of_pos_right h4 hu1
  · rw [hz]
    calc 1 + 6 * 3 ^ k * u ≤ (6 * 3 ^ k + 1) * u := by nlinarith [hu1]
    _ < 4 ^ k * u :=
        Nat.mul_lt_mul_of_pos_right (coeff_even k hk) hu1

/-- Odd depth `a = 2k+1 ≥ 13`: both reduced endpoints are strictly below `z`. -/
theorem collapse_odd_below (k u : ℕ) (hk : 6 ≤ k) (hu : u % 2 = 1) :
    u < 2 ^ (2 * k + 1) * u ∧ 1 + 9 * 3 ^ k * u < 2 ^ (2 * k + 1) * u := by
  have hu1 : 1 ≤ u := by omega
  have hz : 2 ^ (2 * k + 1) * u = (2 * 4 ^ k) * u := by
    have h1 : (2 : ℕ) ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by
      rw [pow_succ']
    rw [h1, ← four_pow_eq]
  constructor
  · rw [hz]
    have h4 : 1 < 2 * 4 ^ k := by
      have : 0 < 4 ^ k := pow_pos (by norm_num) k
      omega
    calc u = 1 * u := by ring
    _ < (2 * 4 ^ k) * u := Nat.mul_lt_mul_of_pos_right h4 hu1
  · rw [hz]
    calc 1 + 9 * 3 ^ k * u ≤ (9 * 3 ^ k + 1) * u := by nlinarith [hu1]
    _ < (2 * 4 ^ k) * u :=
        Nat.mul_lt_mul_of_pos_right (coeff_odd k hk) hu1

/-- Sharpness at `a = 12`: the second arm lands strictly above `z`. -/
theorem sharp_even (u : ℕ) (hu : u % 2 = 1) :
    collatzStep^[12] (6 * (2 ^ 12 * u) + 1) = 1 + 4374 * u ∧
      2 ^ 12 * u < 1 + 4374 * u := by
  have h := (collapse_even 6 u).2
  norm_num at h ⊢
  exact ⟨h, by omega⟩

/-- Sharpness at `a = 11`: the second arm lands strictly above `z`. -/
theorem sharp_odd (u : ℕ) (hu : u % 2 = 1) :
    collatzStep^[12] (6 * (2 ^ 11 * u) + 1) = 1 + 2187 * u ∧
      2 ^ 11 * u < 1 + 2187 * u := by
  have h := (collapse_odd 5 u).2
  norm_num at h ⊢
  exact ⟨h, by omega⟩

theorem reachesOne_step_iff (n : ℕ) :
    reachesOne (collatzStep n) ↔ reachesOne n := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  · rintro ⟨m, hm⟩
    cases m with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hm
      subst hm
      exact ⟨1, rfl⟩
    | succ m =>
      exact ⟨m, by rwa [Function.iterate_succ_apply] at hm⟩

theorem reachesOne_iterate_iff (a n : ℕ) :
    reachesOne (collatzStep^[a] n) ↔ reachesOne n := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (collatzStep n)).trans (reachesOne_step_iff n)

/-- Bridge form of the collapse: in the bridge class `z ≡ 2 [MOD 3]` with
`z = 2^a * u`, `u` odd, `a ≥ 13`, termination of both arms reduces to
termination of endpoints strictly below `z`. The mod-3 hypothesis is not
needed for the reduction; it only pins the bridge class. Payment of the
endpoints by a sparse induction is not claimed. -/
theorem deep_seam_bridge {a u : ℕ} (hu : u % 2 = 1) (ha : 13 ≤ a)
    (_hz3 : (2 ^ a * u) % 3 = 2) :
    ∃ w : ℕ, w < 2 ^ a * u ∧ u < 2 ^ a * u ∧
      (reachesOne (2 ^ a * u) ↔ reachesOne u) ∧
      (reachesOne (6 * (2 ^ a * u) + 1) ↔ reachesOne w) := by
  rcases (⟨a / 2, by omega⟩ : ∃ k, a = 2 * k ∨ a = 2 * k + 1) with ⟨k, rfl | rfl⟩
  · have hk : 7 ≤ k := by omega
    refine ⟨1 + 6 * 3 ^ k * u, (collapse_even_below k u hk hu).2,
      (collapse_even_below k u hk hu).1, ?_, ?_⟩
    · have h := reachesOne_iterate_iff (2 * k) (2 ^ (2 * k) * u)
      rw [(collapse_even k u).1] at h
      exact h.symm
    · have h := reachesOne_iterate_iff (2 * k) (6 * (2 ^ (2 * k) * u) + 1)
      rw [(collapse_even k u).2] at h
      exact h.symm
  · have hk : 6 ≤ k := by omega
    refine ⟨1 + 9 * 3 ^ k * u, (collapse_odd_below k u hk hu).2,
      (collapse_odd_below k u hk hu).1, ?_, ?_⟩
    · have h := reachesOne_iterate_iff (2 * k + 1) (2 ^ (2 * k + 1) * u)
      rw [(collapse_odd k u).1] at h
      exact h.symm
    · have h := reachesOne_iterate_iff ((2 * k + 1) + 1)
        (6 * (2 ^ (2 * k + 1) * u) + 1)
      rw [(collapse_odd k u).2] at h
      exact h.symm

/-- Even-step values of the second arm in the fixed-clock class
`z = 8192 * v`, for `j ≤ 7` two-step blocks. -/
private theorem arm_even_value (j v : ℕ) (hj : j ≤ 7) :
    collatzStep^[2 * j] (6 * (8192 * v) + 1) =
      1 + 3 ^ (j + 1) * 2 ^ (14 - 2 * j) * v := by
  have hpow : 4 ^ j * 2 ^ (14 - 2 * j) = 2 ^ 14 := by
    rw [four_pow_eq, ← pow_add]
    congr 1
    omega
  have harg : 6 * (8192 * v) + 1 = 1 + 4 ^ j * (3 * 2 ^ (14 - 2 * j) * v) := by
    have h49152 : (49152 : ℕ) = 3 * 2 ^ 14 := by norm_num
    calc 6 * (8192 * v) + 1 = 1 + 49152 * v := by ring
    _ = 1 + 4 ^ j * (3 * 2 ^ (14 - 2 * j) * v) := by
          rw [h49152, ← hpow]
          ring
  rw [harg, offset_iterate, pow_succ]
  ring

/-- Odd-step values of the second arm in the fixed-clock class, `j ≤ 6`.
Each odd step increases the value: `T (1 + d) = 2 + 3d/2 > 1 + d`. -/
private theorem arm_odd_value (j v : ℕ) (hj : j ≤ 6) :
    collatzStep^[2 * j + 1] (6 * (8192 * v) + 1) =
      2 + 3 ^ (j + 2) * 2 ^ (13 - 2 * j) * v := by
  rw [Function.iterate_succ_apply', arm_even_value j v (by omega)]
  have harg : 1 + 3 ^ (j + 1) * 2 ^ (14 - 2 * j) * v =
      2 * (3 ^ (j + 1) * 2 ^ (13 - 2 * j) * v) + 1 := by
    have h2 : (2 : ℕ) ^ (14 - 2 * j) = 2 * 2 ^ (13 - 2 * j) := by
      have hexp : 14 - 2 * j = (13 - 2 * j) + 1 := by omega
      rw [hexp, pow_succ']
    rw [h2]
    ring
  rw [harg, step_two_mul_add_one, pow_succ]
  ring

/-- Fixed-clock descent: for `z = 8192 * v` with `v` positive, clock `1`
pays the `z`-arm (`T z = z/2`) and clock `14` pays the `(6z+1)`-arm
(`T^14 (6z+1) = 1 + 6561 * v = 1 + (6561/8192) * z < z`). Step `14` is the
first time the second arm drops below `z`: steps `0`–`13` all stay above
`z`, uniformly over the whole class. -/
theorem fixed_clock (v : ℕ) (hv : 0 < v) :
    collatzStep (8192 * v) = 4096 * v ∧
      collatzStep^[14] (6 * (8192 * v) + 1) = 1 + 6561 * v ∧
      1 + 6561 * v < 8192 * v ∧
      ∀ n : ℕ, n < 14 → 8192 * v < collatzStep^[n] (6 * (8192 * v) + 1) := by
  refine ⟨?_, ?_, by omega, ?_⟩
  · have harg : 8192 * v = 2 * (4096 * v) := by ring
    rw [harg, step_two_mul]
  · have h := arm_even_value 7 v (by norm_num)
    show collatzStep^[2 * 7] (6 * (8192 * v) + 1) =
      1 + 3 ^ (7 + 1) * 2 ^ (14 - 2 * 7) * v
    exact h
  · intro n hn
    rcases (⟨n / 2, by omega⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1) with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 6 := by omega
      rw [arm_even_value j v (by omega)]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega
    · have hj : j ≤ 6 := by omega
      rw [arm_odd_value j v hj]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega

/-- Bridge form of fixed-clock descent: in the bridge class `z ≡ 2 [MOD 3]`
with `2^13 ∣ z` and `z` positive, termination of both arms reduces to
endpoints strictly below `z`, both `≡ 1 [MOD 3]`, at clocks `1` and `14`.
Sparse-rank payment of the endpoints is not claimed. -/
theorem fixed_clock_bridge {z : ℕ} (hz : 0 < z) (hdvd : 8192 ∣ z)
    (hz3 : z % 3 = 2) :
    ∃ w : ℕ, w < z ∧ w % 3 = 1 ∧ (z / 2) % 3 = 1 ∧ z / 2 < z ∧
      (reachesOne z ↔ reachesOne (z / 2)) ∧
      (reachesOne (6 * z + 1) ↔ reachesOne w) := by
  obtain ⟨v, rfl⟩ := hdvd
  have hv : 0 < v := by omega
  obtain ⟨hstep, h14, hbelow, -⟩ := fixed_clock v hv
  refine ⟨1 + 6561 * v, hbelow, by omega, by omega, by omega, ?_, ?_⟩
  · have h := reachesOne_iterate_iff 1 (8192 * v)
    simp only [Function.iterate_one, hstep] at h
    have hdiv : 8192 * v / 2 = 4096 * v := by omega
    rw [hdiv]
    exact h.symm
  · have h := reachesOne_iterate_iff 14 (6 * (8192 * v) + 1)
    rw [h14] at h
    exact h.symm

end Collatz.DeepSeam

#print axioms Collatz.DeepSeam.collapse_even
#print axioms Collatz.DeepSeam.collapse_odd
#print axioms Collatz.DeepSeam.collapse_even_below
#print axioms Collatz.DeepSeam.collapse_odd_below
#print axioms Collatz.DeepSeam.sharp_even
#print axioms Collatz.DeepSeam.sharp_odd
#print axioms Collatz.DeepSeam.deep_seam_bridge
#print axioms Collatz.DeepSeam.fixed_clock
#print axioms Collatz.DeepSeam.fixed_clock_bridge
