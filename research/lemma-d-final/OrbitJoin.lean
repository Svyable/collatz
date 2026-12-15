import LemmaDSteps

/-! # Exact orbit joins of affine rays: clock offset telescopes

Core-only Lean (no Mathlib), Lean 4.35.0-rc2.

An affine ray has stride `2^val * oddPart`. A *pure orbit join*
transports a ray by an exact orbit segment `run J` (shortcut Collatz
iterate): the stride valuation drops by exactly `J`, so the clock
offset of the join is `val' - val = -J`, i.e. the difference of the
stride valuations. Stacked joins telescope: the total offset of any
path of pure orbit joins depends only on the endpoint valuations,
never on intermediate strides. In particular a cycle has total
offset `0`, and two pure-orbit routes between the same endpoints
have equal net offset — pure orbit joins cannot buy net asynchrony
(the Profile214 arms point). An intermediate stride can help *find*
a route (existence of a legal word), but it cannot change the net
offset.

Exact label: this identity governs pure orbit joins only. A
rank-paid comparison is a different edge type — it is not a pure
orbit join and is not bounded by this identity; it must enter the
graph as its own edge with its own rank license. Nothing here
claims a paid edge exists or crosses any cut.
-/

namespace OrbitJoin

/-- Affine ray with stride factored as `2^val * oddPart`. -/
structure Ray where
  base : Nat
  stride : Nat
  val : Nat
  oddPart : Nat
  stride_eq : stride = 2 ^ val * oddPart
  oddPart_odd : oddPart % 2 = 1

/-- Clock offset of a join: difference of stride valuations. -/
def joinOffset (r₁ r₂ : Ray) : Int :=
  (r₂.val : Int) - (r₁.val : Int)

/-- Two stacked joins telescope. -/
theorem joinOffset_telescope (a b c : Ray) :
    joinOffset a b + joinOffset b c = joinOffset a c := by
  unfold joinOffset
  omega

/-- A two-cycle has zero net offset. -/
theorem joinOffset_cycle (a b : Ray) :
    joinOffset a b + joinOffset b a = 0 := by
  unfold joinOffset
  omega

/-- Total offset of a path of joins. -/
def pathOffset : List Ray → Int
  | [] => 0
  | [_] => 0
  | a :: b :: rest => joinOffset a b + pathOffset (b :: rest)

/-- **Telescope identity:** path offset depends only on endpoints. -/
theorem pathOffset_eq (a b : Ray) (rest : List Ray) :
    pathOffset (a :: rest ++ [b]) = joinOffset a b := by
  induction rest generalizing a with
  | nil =>
    show pathOffset [a, b] = joinOffset a b
    have e0 : pathOffset [b] = 0 := rfl
    show joinOffset a b + pathOffset [b] = joinOffset a b
    rw [e0]
    omega
  | cons x rest ih =>
    have e1 : a :: (x :: rest) ++ [b] = a :: x :: (rest ++ [b]) := rfl
    rw [e1]
    show joinOffset a x + pathOffset (x :: rest ++ [b])
        = joinOffset a b
    rw [ih x]
    exact joinOffset_telescope a x b

/-- Any pure-orbit cycle has zero net offset: no net asynchrony. -/
theorem pathOffset_cycle (a : Ray) (rest : List Ray) :
    pathOffset (a :: rest ++ [a]) = 0 := by
  rw [pathOffset_eq]
  unfold joinOffset
  omega

/-- Two pure-orbit routes with the same endpoints have equal net
offset, whatever intermediate strides they pass through. -/
theorem pathOffset_route_independent (a b : Ray)
    (rest₁ rest₂ : List Ray) :
    pathOffset (a :: rest₁ ++ [b]) = pathOffset (a :: rest₂ ++ [b]) := by
  rw [pathOffset_eq, pathOffset_eq]

/-! ### Exact orbit join: stride valuation drops by the clock length -/

/-- Shifting by any multiple of `2^J` preserves the first-`J` odd
count and shifts `run J` by that multiple of `3^(oddCount J x)`
(iterate `LemmaD.run_shift`). -/
theorem shift_multiple (J x m : Nat) :
    LemmaD.oddCount J (x + m * 2 ^ J) = LemmaD.oddCount J x ∧
    LemmaD.run J (x + m * 2 ^ J)
      = LemmaD.run J x + m * 3 ^ (LemmaD.oddCount J x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : x + (m + 1) * 2 ^ J = (x + m * 2 ^ J) + 2 ^ J := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [e1, LemmaD.oddCount_shift, LemmaD.run_shift, ih.1, ih.2]
    constructor
    · rfl
    · simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- **Exact orbit join.** A ray of stride `(u * 2^v) * 2^J`
(valuation `J + v`, odd part `u`) transported by the exact orbit
segment `run J` becomes a ray of stride `2^v * (u * 3^o)`
(valuation `v`, odd part `u * 3^o`, where `o` is the odd count of
the base point). Clock offset `v - (J + v) = -J`: exactly the
difference of stride valuations. -/
theorem exact_orbit_join {J v u x : Nat} (hu : u % 2 = 1) :
    (∀ t, LemmaD.run J (x + t * ((u * 2 ^ v) * 2 ^ J))
        = LemmaD.run J x
          + t * ((u * 2 ^ v) * 3 ^ (LemmaD.oddCount J x)))
    ∧ (u * 2 ^ v) * 3 ^ (LemmaD.oddCount J x)
        = 2 ^ v * (u * 3 ^ (LemmaD.oddCount J x))
    ∧ (u * 3 ^ (LemmaD.oddCount J x)) % 2 = 1
    ∧ ((v : Int) - ((J + v : Nat) : Int)) = -(J : Int) := by
  refine ⟨fun t => ?_, by ac_rfl, ?_, by omega⟩
  · have e1 : x + t * ((u * 2 ^ v) * 2 ^ J)
        = x + (t * (u * 2 ^ v)) * 2 ^ J := by ac_rfl
    rw [e1, (shift_multiple J x (t * (u * 2 ^ v))).2]
    congr 1
    ac_rfl
  · have h3 : (3 : Nat) ^ (LemmaD.oddCount J x) % 2 = 1 := by
      have h := Nat.pow_mod 3 (LemmaD.oddCount J x) 2
      simp at h
      omega
    have h := Nat.mul_mod u (3 ^ (LemmaD.oddCount J x)) 2
    rw [hu, h3] at h
    omega

/-- The exact orbit join as a `Ray` join: offset is `-J`. -/
theorem exact_orbit_join_offset {J v u x : Nat} (hu : u % 2 = 1) :
    joinOffset
      ⟨x, (u * 2 ^ v) * 2 ^ J, J + v, u, by
        rw [Nat.pow_add]
        ac_rfl, hu⟩
      ⟨LemmaD.run J x, 2 ^ v * (u * 3 ^ (LemmaD.oddCount J x)), v,
        u * 3 ^ (LemmaD.oddCount J x), rfl,
        (exact_orbit_join (J := J) (v := v) (u := u) (x := x) hu).2.2.1⟩
      = -(J : Int) := by
  unfold joinOffset
  simp only
  omega

#print axioms pathOffset_eq
#print axioms pathOffset_cycle
#print axioms exact_orbit_join
#print axioms exact_orbit_join_offset

end OrbitJoin
