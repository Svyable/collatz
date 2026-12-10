import Init

/-! # Inverse Bridge Contraction (Collatz scale-up)

Lean certification of Sven's "Inverse Bridge Contraction" (Svyable/postprint,
branch `research/collatz-g2-frontier-20261209`, commit `dd15214`,
`research/collatz-inverse-bridge-contraction-20261210.md`).
Written proof complete there; this file is the Lean certification.

`T` is the shortcut Collatz map on positive naturals
(`T(n) = n/2` if `n` even, `(3n+1)/2` if `n` odd).
`x ~ y` (`ibMeet x y`) denotes a meeting of forward iterates at possibly
unequal times. `B(z)` (`ibBridge z`) means `z ~ 6z+1`; `C(z)`
(`ibCompanion z`) means `z ~ 2z+1`.

Core-only: this file imports only `Init` and defines its own iteration
(`ibIter`), so it verifies with standalone `lean` without Mathlib.
`ibT` is the same function as `collatzStep` in `Collatz/Engine.lean`
(identical body); `ibIter n x` is `collatzStep^[n] x` in Mathlib notation.

## Certified here

* (a) The two contraction identities, for `z = 27k-1`, `w = 24k-1`, `k ≥ 1`:
  `ibIter 2 w = 2z+1` and `ibIter 3 (6w+1) = 6z+1`
  (`inverseBridge_identities`).
* (b) The least-failure reduction: under the least-failure hypothesis
  (every `m < z` with `m ≡ 2 mod 3` satisfies `B(m)`),
  `B(z) ↔ C(z)` (`inverseBridge_reduction`). In particular the factor-six
  bridge is traded for the factor-two companion relation.
* (c) The `C(z)` case analysis, as proved in the note:
  - `z = 4a+2`: direct meeting, `C(z)` holds outright
    (`companion_direct_even`, `companion_direct_even_meet`).
  - `z = 4a`: `C(z) ↔ B(a)` with `a ≡ 2 mod 3`, `0 < a < z`
    (`companion_even_reduce`, `companion_even_reduce_iff`,
    `companion_even_reduce_descent`).
  - `z` odd, `g = v₂(3^r u - 1) = 1`: direct meeting
    (`companion_odd_g1`, `companion_odd_g1_meet`).
  - `z` odd, `g ≥ 2`: `C(z) ↔ B(t)` with `t = (3^r u - 1)/4`,
    `t ≡ 2 mod 3` (`companion_odd_g2`, `companion_odd_g2_iff`,
    `companion_t_mod3`); `t < z` for `r ≤ 3` (`companion_t_lt`),
    `t > z` for `r ≥ 4` (`companion_t_gt`).
  - The surviving case — odd `z` with `r ≥ 4` and `g ≥ 2` — is pinned
    as the open obligation (`inverseBridgeSurvivor`,
    `inverseBridgeObligation`), NOT claimed proved.

Exact replay (65,536 consecutive parameters in `z ≡ 26 mod 27`,
`scripts/inverse_bridge_replay.py`): direct_even=16384,
even_reduce=16384, direct_odd=16384, odd_reduce=14336, nondecrease=2048.
96.875% meet or strictly reduce, 3.125% surviving — on the tested
progression only; the symbolic identities above prove the infinite
subclasses.
-/

/-- [DEF] The shortcut Collatz map: halve evens, send odd `n` to `(3n+1)/2`.
    Same function as `collatzStep` in `Collatz/Engine.lean`. -/
def ibT (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- [DEF] `ibIter n x` is the `n`-fold iterate of `ibT` applied to `x`. -/
def ibIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => ibT (ibIter n x)

/-- [DEF] `x ~ y`: the forward orbits of `x` and `y` meet at possibly
    unequal times. -/
def ibMeet (x y : Nat) : Prop := ∃ i j : Nat, ibIter i x = ibIter j y

/-- [DEF] The affine bridge relation `B(z)`: `z ~ 6z+1`. -/
def ibBridge (z : Nat) : Prop := ibMeet z (6 * z + 1)

/-- [DEF] The companion relation `C(z)`: `z ~ 2z+1`. -/
def ibCompanion (z : Nat) : Prop := ibMeet z (2 * z + 1)

/-! ### Iteration algebra -/

theorem ibIter_one (x : Nat) : ibIter 1 x = ibT x := rfl

theorem ibIter_two (x : Nat) : ibIter 2 x = ibT (ibT x) := rfl

theorem ibIter_three (x : Nat) : ibIter 3 x = ibT (ibT (ibT x)) := rfl

theorem ibIter_comm (n : Nat) (x : Nat) : ibIter n (ibT x) = ibT (ibIter n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ibT (ibIter n (ibT x)) = ibT (ibT (ibIter n x))
    rw [ih]

theorem ibIter_add (m n : Nat) (x : Nat) :
    ibIter (m + n) x = ibIter m (ibIter n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ibT (ibIter (m + n) x) = ibIter m (ibT (ibIter n x))
    rw [ih, ibIter_comm]

theorem ibIter_swap (m n : Nat) (x : Nat) :
    ibIter m (ibIter n x) = ibIter n (ibIter m x) := by
  rw [← ibIter_add, ← ibIter_add, Nat.add_comm]

/-! ### The meeting relation is an equivalence -/

theorem ibMeet_symm {x y : Nat} (h : ibMeet x y) : ibMeet y x := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

theorem ibMeet_trans {x y z : Nat} (hxy : ibMeet x y) (hyz : ibMeet y z) :
    ibMeet x z := by
  obtain ⟨i, j, hij⟩ := hxy
  obtain ⟨p, q, hpq⟩ := hyz
  refine ⟨p + i, q + j, ?_⟩
  rw [ibIter_add, ibIter_add, hij, ibIter_swap, hpq,
    ← ibIter_add, ← ibIter_add, Nat.add_comm]

/-- Transporting a meeting along two finite walks: if `x` reaches `y` in
    `a` steps and `u` reaches `v` in `b` steps, then `x ~ u` iff `y ~ v`. -/
theorem ibMeet_transport {x y u v a b : Nat} (hx : ibIter a x = y)
    (hu : ibIter b u = v) : ibMeet x u ↔ ibMeet y v := by
  constructor
  · intro h
    obtain ⟨i, j, h⟩ := h
    refine ⟨i + b, j + a, ?_⟩
    have h1 : ibIter (i + (a + b)) x = ibIter (j + (a + b)) u := by
      have hh : ibIter (a + b) (ibIter i x) = ibIter (a + b) (ibIter j u) := by
        rw [h]
      rw [ibIter_swap, ← ibIter_add, ibIter_swap, ← ibIter_add] at hh
      exact hh
    rw [← hx, ← hu, ← ibIter_add, ← ibIter_add,
      show i + b + a = i + (a + b) by omega,
      show j + a + b = j + (a + b) by omega]
    exact h1
  · intro h
    obtain ⟨p, q, h⟩ := h
    refine ⟨p + a, q + b, ?_⟩
    rw [ibIter_add, ibIter_add, hx, hu]
    exact h

/-! ### (a) The two contraction identities -/

/-- The two exact paths for `z = 27k-1`, `w = 24k-1`, `k ≥ 1`:
    `w → 36k-1 → 54k-1 = 2z+1` and
    `6w+1 → 216k-7 → 324k-10 → 162k-5 = 6z+1`. -/
theorem inverseBridge_identities (k : Nat) (hk : 1 ≤ k) :
    ibIter 2 (24 * k - 1) = 2 * (27 * k - 1) + 1 ∧
    ibIter 3 (6 * (24 * k - 1) + 1) = 6 * (27 * k - 1) + 1 := by
  have s1 : ibT (24 * k - 1) = 36 * k - 1 := by unfold ibT; split <;> omega
  have s2 : ibT (36 * k - 1) = 54 * k - 1 := by unfold ibT; split <;> omega
  have t1 : ibT (6 * (24 * k - 1) + 1) = 216 * k - 7 := by unfold ibT; split <;> omega
  have t2 : ibT (216 * k - 7) = 324 * k - 10 := by unfold ibT; split <;> omega
  have t3 : ibT (324 * k - 10) = 162 * k - 5 := by unfold ibT; split <;> omega
  constructor
  · rw [ibIter_two, s1, s2]; omega
  · rw [ibIter_three, t1, t2, t3]; omega

/-! ### (b) The least-failure reduction `B(z) ↔ C(z)` -/

/-- Under the least-failure hypothesis (every smaller `m ≡ 2 mod 3`
    satisfies `B(m)`), the bridge `B(z)` for `z = 27k-1` is equivalent to
    the companion `C(z)`. In particular `B(z)` follows from `z ~ 2z+1`:
    the factor-six bridge is traded for a factor-two companion relation.
    It is NOT claimed that `B(w)` alone implies `B(z)`. -/
theorem inverseBridge_reduction (k : Nat) (hk : 1 ≤ k)
    (hmin : ∀ m : Nat, m < 27 * k - 1 → m % 3 = 2 → ibBridge m) :
    ibBridge (27 * k - 1) ↔ ibCompanion (27 * k - 1) := by
  have hwlt : 24 * k - 1 < 27 * k - 1 := by omega
  have hwmod : (24 * k - 1) % 3 = 2 := by omega
  have hBw : ibBridge (24 * k - 1) := hmin _ hwlt hwmod
  have hid := inverseBridge_identities k hk
  have htrans : ibMeet (2 * (27 * k - 1) + 1) (6 * (27 * k - 1) + 1) :=
    (ibMeet_transport hid.1 hid.2).mp hBw
  constructor
  · intro hBz
    exact ibMeet_trans hBz (ibMeet_symm htrans)
  · intro hCz
    exact ibMeet_trans hCz htrans

/-! ### (c) The companion case analysis — even `z` -/

/-- If `z = 4a+2`, then `T²(z) = 3a+2 = T³(2z+1)`: an exact meeting. -/
theorem companion_direct_even (a : Nat) :
    ibIter 2 (4 * a + 2) = ibIter 3 (2 * (4 * a + 2) + 1) := by
  have s1 : ibT (4 * a + 2) = 2 * a + 1 := by unfold ibT; split <;> omega
  have s2 : ibT (2 * a + 1) = 3 * a + 2 := by unfold ibT; split <;> omega
  have t1 : ibT (2 * (4 * a + 2) + 1) = 12 * a + 8 := by unfold ibT; split <;> omega
  have t2 : ibT (12 * a + 8) = 6 * a + 4 := by unfold ibT; split <;> omega
  have t3 : ibT (6 * a + 4) = 3 * a + 2 := by unfold ibT; split <;> omega
  rw [ibIter_two, ibIter_three, s1, s2, t1, t2, t3]

/-- If `z = 4a+2`, the companion `C(z)` holds outright. -/
theorem companion_direct_even_meet (a : Nat) : ibCompanion (4 * a + 2) :=
  ⟨2, 3, companion_direct_even a⟩

/-- If `z = 4a`, then `T²(z) = a` and `T²(2z+1) = 6a+1`. -/
theorem companion_even_reduce (a : Nat) :
    ibIter 2 (4 * a) = a ∧ ibIter 2 (2 * (4 * a) + 1) = 6 * a + 1 := by
  have s1 : ibT (4 * a) = 2 * a := by unfold ibT; split <;> omega
  have s2 : ibT (2 * a) = a := by unfold ibT; split <;> omega
  have t1 : ibT (2 * (4 * a) + 1) = 12 * a + 2 := by unfold ibT; split <;> omega
  have t2 : ibT (12 * a + 2) = 6 * a + 1 := by unfold ibT; split <;> omega
  constructor
  · rw [ibIter_two, s1, s2]
  · rw [ibIter_two, t1, t2]

/-- If `z = 4a`, then `C(z)` holds iff `B(a)`. -/
theorem companion_even_reduce_iff (a : Nat) :
    ibCompanion (4 * a) ↔ ibBridge a := by
  have h := companion_even_reduce a
  exact ibMeet_transport h.1 h.2

/-- The reduction target `a` is strictly smaller and `≡ 2 mod 3`
    whenever `z = 4a` is. -/
theorem companion_even_reduce_descent (a : Nat) (ha : 0 < a)
    (hmod : (4 * a) % 3 = 2) : a < 4 * a ∧ a % 3 = 2 := by omega

/-! ### (c) The companion case analysis — odd `z`: the climb -/

/-- One climb step: for `s ≥ 1`, `v ≥ 1`,
    `T(2^s * v - 1) = 3 * (2^(s-1) * v) - 1`. -/
theorem ibT_climb_step {s v : Nat} (hs : 1 ≤ s) (hv : 1 ≤ v) :
    ibT (2 ^ s * v - 1) = 3 * (2 ^ (s - 1) * v) - 1 := by
  have hpow : 2 ^ s * v = 2 * (2 ^ (s - 1) * v) := by
    cases s with
    | zero => omega
    | succ t =>
      show (2 ^ t * 2) * v = 2 * (2 ^ t * v)
      ac_rfl
  have hpos : 1 ≤ 2 ^ (s - 1) * v :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hv
  unfold ibT
  split <;> omega

/-- The full opening climb: `T^r(2^r * u - 1) = 3^r * u - 1` for `u ≥ 1`. -/
theorem ibT_climb (r : Nat) : ∀ u : Nat, 1 ≤ u →
    ibIter r (2 ^ r * u - 1) = 3 ^ r * u - 1 := by
  induction r with
  | zero =>
    intro u hu
    show 2 ^ 0 * u - 1 = 3 ^ 0 * u - 1
    rw [Nat.pow_zero]
  | succ r ih =>
    intro u hu
    have hstep : ibIter (r + 1) (2 ^ (r + 1) * u - 1) =
        ibIter r (ibT (2 ^ (r + 1) * u - 1)) :=
      (ibIter_comm r _).symm
    rw [hstep, ibT_climb_step (by omega : 1 ≤ r + 1) hu]
    have harg : 3 * (2 ^ (r + 1 - 1) * u) - 1 = 2 ^ r * (3 * u) - 1 := by
      congr 1
      show 3 * (2 ^ r * u) = 2 ^ r * (3 * u)
      ac_rfl
    rw [harg, ih (3 * u) (by omega)]
    show 3 ^ r * (3 * u) - 1 = (3 ^ r * 3) * u - 1
    congr 1
    ac_rfl

/-! ### (c) The companion case analysis — odd `z`, `g = 1` and `g ≥ 2` -/

/-- If `z = 2^r * u - 1` is odd with `g = v₂(3^r * u - 1) = 1`, i.e.
    `3^r * u - 1 = 2 * w` with `w` odd, then
    `T^(r+2)(z) = T^(r+3)(2z+1) = (3w+1)/2`: an exact meeting. -/
theorem companion_odd_g1 (r u w : Nat) (_hr : 1 ≤ r) (hu : u % 2 = 1)
    (hw : 3 ^ r * u - 1 = 2 * w) (hwodd : w % 2 = 1) :
    ibIter (r + 2) (2 ^ r * u - 1) = ibIter (r + 3) (2 * (2 ^ r * u - 1) + 1) := by
  have hu1 : 1 ≤ u := by omega
  have h2 : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
    show (2 ^ r * 2) * u = 2 * (2 ^ r * u)
    ac_rfl
  have h3 : 3 ^ (r + 1) * u = 3 * (3 ^ r * u) := by
    show (3 ^ r * 3) * u = 3 * (3 ^ r * u)
    ac_rfl
  have hpos : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hu1
  have hposX : 1 ≤ 3 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hu1
  have harg : 2 * (2 ^ r * u - 1) + 1 = 2 ^ (r + 1) * u - 1 := by omega
  have hL : ibIter (r + 2) (2 ^ r * u - 1) = (3 * w + 1) / 2 := by
    rw [(show r + 2 = 2 + r by omega), ibIter_add, ibT_climb r u hu1, ibIter_two, hw]
    have e1 : ibT (2 * w) = w := by unfold ibT; split <;> omega
    have e2 : ibT w = (3 * w + 1) / 2 := by unfold ibT; split <;> omega
    rw [e1, e2]
  have hR : ibIter (r + 3) (2 * (2 ^ r * u - 1) + 1) = (3 * w + 1) / 2 := by
    rw [harg, (show r + 3 = 2 + (r + 1) by omega), ibIter_add,
      ibT_climb (r + 1) u hu1, ibIter_two]
    have hval : 3 ^ (r + 1) * u - 1 = 2 * (3 * w + 1) := by omega
    rw [hval]
    have e1 : ibT (2 * (3 * w + 1)) = 3 * w + 1 := by unfold ibT; split <;> omega
    have e2 : ibT (3 * w + 1) = (3 * w + 1) / 2 := by unfold ibT; split <;> omega
    rw [e1, e2]
  rw [hL, hR]

/-- If `z` is odd with `g = 1`, the companion `C(z)` holds outright. -/
theorem companion_odd_g1_meet (r u w : Nat) (hr : 1 ≤ r) (hu : u % 2 = 1)
    (hw : 3 ^ r * u - 1 = 2 * w) (hwodd : w % 2 = 1) :
    ibCompanion (2 ^ r * u - 1) :=
  ⟨r + 2, r + 3, companion_odd_g1 r u w hr hu hw hwodd⟩

/-- If `z = 2^r * u - 1` is odd with `g = v₂(3^r * u - 1) ≥ 2`, i.e.
    `3^r * u - 1 = 4 * t`, then `T^(r+2)(z) = t` and
    `T^(r+2)(2z+1) = 6t+1`. -/
theorem companion_odd_g2 (r u t : Nat) (_hr : 1 ≤ r) (hu : u % 2 = 1)
    (ht : 3 ^ r * u - 1 = 4 * t) :
    ibIter (r + 2) (2 ^ r * u - 1) = t ∧
    ibIter (r + 2) (2 * (2 ^ r * u - 1) + 1) = 6 * t + 1 := by
  have hu1 : 1 ≤ u := by omega
  have h2 : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by
    show (2 ^ r * 2) * u = 2 * (2 ^ r * u)
    ac_rfl
  have h3 : 3 ^ (r + 1) * u = 3 * (3 ^ r * u) := by
    show (3 ^ r * 3) * u = 3 * (3 ^ r * u)
    ac_rfl
  have hpos : 1 ≤ 2 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hu1
  have hposX : 1 ≤ 3 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hu1
  have harg : 2 * (2 ^ r * u - 1) + 1 = 2 ^ (r + 1) * u - 1 := by omega
  constructor
  · rw [(show r + 2 = 2 + r by omega), ibIter_add, ibT_climb r u hu1, ibIter_two, ht]
    have e1 : ibT (4 * t) = 2 * t := by unfold ibT; split <;> omega
    have e2 : ibT (2 * t) = t := by unfold ibT; split <;> omega
    rw [e1, e2]
  · rw [harg, (show r + 2 = 1 + (r + 1) by omega), ibIter_add,
      ibT_climb (r + 1) u hu1, ibIter_one]
    have hval : 3 ^ (r + 1) * u - 1 = 12 * t + 2 := by omega
    rw [hval]
    unfold ibT; split <;> omega

/-- If `z` is odd with `g ≥ 2`, then `C(z)` holds iff `B(t)`. -/
theorem companion_odd_g2_iff (r u t : Nat) (hr : 1 ≤ r) (hu : u % 2 = 1)
    (ht : 3 ^ r * u - 1 = 4 * t) :
    ibCompanion (2 ^ r * u - 1) ↔ ibBridge t := by
  have h := companion_odd_g2 r u t hr hu ht
  exact ibMeet_transport h.1 h.2

/-- The reduction target `t = (3^r * u - 1)/4` satisfies `t ≡ 2 mod 3`. -/
theorem companion_t_mod3 (r u t : Nat) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (ht : 3 ^ r * u - 1 = 4 * t) :
    t % 3 = 2 := by
  have h3div : 3 ^ r * u = 3 * (3 ^ (r - 1) * u) := by
    cases r with
    | zero => omega
    | succ s =>
      show (3 ^ s * 3) * u = 3 * (3 ^ s * u)
      ac_rfl
  have hpos : 1 ≤ 3 ^ r * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hu
  omega

/-- For `r ≤ 3` the reduction target is strictly smaller:
    `(4·2^r - 3^r) * u > 3` (coefficients 5, 7, 5). -/
theorem companion_t_lt (r u t : Nat) (hr : 1 ≤ r) (hr3 : r ≤ 3) (hu : 1 ≤ u)
    (ht : 3 ^ r * u - 1 = 4 * t) :
    t < 2 ^ r * u - 1 := by
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · show t < 2 * u - 1
    have ht1 : 3 * u - 1 = 4 * t := ht
    omega
  · have h2 : (2 : Nat) ^ 2 = 4 := by decide
    have h3 : (3 : Nat) ^ 2 = 9 := by decide
    rw [h3] at ht
    rw [h2] at ⊢
    omega
  · have h2 : (2 : Nat) ^ 3 = 8 := by decide
    have h3 : (3 : Nat) ^ 3 = 27 := by decide
    rw [h3] at ht
    rw [h2] at ⊢
    omega

/-- `3^r > 4·2^r` for `r ≥ 4`: the ratio `3/2` overtakes the factor 4. -/
theorem pow34 : ∀ n : Nat, 4 * 2 ^ (4 + n) < 3 ^ (4 + n) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hY : 1 ≤ 3 ^ (4 + n) := Nat.pow_pos (by decide : 0 < 3)
    have e2 : (2 : Nat) ^ (4 + (n + 1)) = 2 ^ (4 + n) * 2 := rfl
    have e3 : (3 : Nat) ^ (4 + (n + 1)) = 3 ^ (4 + n) * 3 := rfl
    rw [e2, e3]
    omega

/-- For `r ≥ 4` the reduction target is strictly LARGER: no descent is
    claimed there. This is the surviving case. -/
theorem companion_t_gt (r u t : Nat) (hr : 4 ≤ r) (hu : 1 ≤ u)
    (ht : 3 ^ r * u - 1 = 4 * t) :
    2 ^ r * u - 1 < t := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, r = 4 + n := ⟨r - 4, by omega⟩
  subst hn
  have h34 := pow34 n
  have hmul : 4 * (2 ^ (4 + n) * u) < 3 ^ (4 + n) * u := by
    have h := Nat.mul_lt_mul_of_pos_right h34 hu
    rwa [show (4 * 2 ^ (4 + n)) * u = 4 * (2 ^ (4 + n) * u) by ac_rfl] at h
  have hposA : 1 ≤ 2 ^ (4 + n) * u :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hu
  omega

/-! ### The surviving frontier — [OPEN], not proved -/

/-- [OPEN] The surviving frontier: odd `z = 2^r * u - 1` with `r ≥ 4` and
    `g = v₂(3^r * u - 1) ≥ 2`, phrased as `3^r * u - 1 = 4 * t`.
    Within `z ≡ 26 mod 27`, only these inputs survive the contraction. -/
def inverseBridgeSurvivor (z : Nat) : Prop :=
  ∃ r u : Nat, 4 ≤ r ∧ u % 2 = 1 ∧ z = 2 ^ r * u - 1 ∧
    ∃ t : Nat, 3 ^ r * u - 1 = 4 * t

/-- [OPEN] The exact remaining obligation: a least failing bridge
    `z = 27k-1` (every smaller `m ≡ 2 mod 3` satisfies `B(m)`, but `z`
    does not) must be a survivor. The inverse contraction does not itself
    close this case. The new target is a smaller bridge transport for `t`,
    or a different inverse factor closing this residual class. -/
def inverseBridgeObligation : Prop :=
  ∀ k : Nat, 1 ≤ k →
    (∀ m : Nat, m < 27 * k - 1 → m % 3 = 2 → ibBridge m) →
    ¬ ibBridge (27 * k - 1) →
    inverseBridgeSurvivor (27 * k - 1)
