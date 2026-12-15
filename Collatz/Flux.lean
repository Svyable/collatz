import Collatz.Engine

/-!
# Collatz boundary flux
An independent linearization of shortcut-invariant integer labels.
The conservation laws are exact in both directions, not a convergence
heuristic. The rank interface has no dependency on Principia's code.
-/

namespace Collatz.Flux

def Invariant (f : ℕ → ℤ) : Prop := ∀ n, f n = f (collatzStep n)

def difference (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n+1) - f n

/-- A discrete boundary cochain satisfying the dyadic and triadic
conservation equations induced by the shortcut map. -/
structure BoundaryFlux where
  edge : ℕ → ℤ
  dyadic : ∀ n, edge (2*n) + edge (2*n+1) = edge n
  triadic : ∀ n, edge (3*n+2) + edge (3*n+3) + edge (3*n+4) =
    edge (2*n+1) + edge (2*n+2)

private theorem even_step (n : ℕ) : collatzStep (2*n) = n := by
  unfold collatzStep
  split_ifs <;> omega

private theorem odd_step (n : ℕ) : collatzStep (2*n+1) = 3*n+2 := by
  unfold collatzStep
  split_ifs <;> omega

def ofInvariant (f : ℕ → ℤ) (hf : Invariant f) : BoundaryFlux where
  edge := difference f
  dyadic := by
    intro n
    have h0 := hf (2*n)
    have h1 := hf (2*(n+1))
    rw [even_step] at h0 h1
    rw [show 2*(n+1) = 2*n+2 by omega] at h1
    change f (2*n+1) - f (2*n) + (f (2*n+2) - f (2*n+1)) =
      f (n+1) - f n
    omega
  triadic := by
    intro n
    have h0 := hf (2*n+1)
    have h1 := hf (2*(n+1)+1)
    rw [odd_step] at h0 h1
    rw [show 2*(n+1)+1 = 2*n+3 by omega,
      show 3*(n+1)+2 = 3*n+5 by omega] at h1
    change f (3*n+3) - f (3*n+2) + (f (3*n+4) - f (3*n+3)) +
      (f (3*n+5) - f (3*n+4)) =
      f (2*n+2) - f (2*n+1) + (f (2*n+3) - f (2*n+2))
    omega

/-- Integrate the boundary cochain from zero. Additive constants are lost. -/
def primitive (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => primitive d n + d n

theorem primitive_step (d : ℕ → ℤ) (n : ℕ) :
    primitive d (n+1) = primitive d n + d n := rfl

private theorem primitive_two (d : ℕ → ℤ) (n : ℕ) :
    primitive d (n+2) = primitive d n + d n + d (n+1) := rfl

private theorem primitive_three (d : ℕ → ℤ) (n : ℕ) :
    primitive d (n+3) = primitive d n + d n + d (n+1) + d (n+2) := rfl

theorem primitive_even (D : BoundaryFlux) (n : ℕ) :
    primitive D.edge (2*n) = primitive D.edge n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, primitive_two, ih, primitive_step]
    have h := D.dyadic n
    omega

theorem primitive_odd (D : BoundaryFlux) (n : ℕ) :
    primitive D.edge (2*n+1) = primitive D.edge (3*n+2) := by
  induction n with
  | zero =>
    change primitive D.edge 1 = primitive D.edge 2
    exact (primitive_even D 1).symm
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,
      show 3*(n+1)+2 = (3*n+2)+3 by omega,
      primitive_two, primitive_three, ih]
    have h := D.triadic n
    change D.edge (3*n+2) + D.edge (3*n+2+1) + D.edge (3*n+2+2) =
      D.edge (2*n+1) + D.edge (2*n+1+1) at h
    omega

/-- The conservation laws are sufficient, not just necessary. -/
theorem primitive_invariant (D : BoundaryFlux) : Invariant (primitive D.edge) := by
  intro n
  by_cases h : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2*m := ⟨n/2, by omega⟩
    rw [even_step]
    exact primitive_even D m
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2*m+1 := ⟨n/2, by omega⟩
    rw [odd_step]
    exact primitive_odd D m

theorem difference_primitive (D : BoundaryFlux) (n : ℕ) :
    difference (primitive D.edge) n = D.edge n := by
  unfold difference
  rw [primitive_step]
  omega

theorem primitive_difference (f : ℕ → ℤ) (n : ℕ) :
    primitive (difference f) n = f n - f 0 := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    rw [primitive_step, ih]
    unfold difference
    omega

/-- The comparison P(B) ↔ P(9B−1) becomes a SINGLE adjacent edge,
with no auxiliary comparison at a smaller family parent. -/
theorem gate_edge {f : ℕ → ℤ} (hf : Invariant f) {B : ℕ} (hB : 0 < B) :
    difference f (4*B-1) = f B - f (9*B-1) := by
  have e0 : collatzStep (4*B) = 2*B := by
    unfold collatzStep
    split_ifs <;> omega
  have e1 : collatzStep (4*B-1) = 6*B-1 := by
    unfold collatzStep
    split_ifs <;> omega
  have e2 : collatzStep (6*B-1) = 9*B-1 := by
    unfold collatzStep
    split_ifs <;> omega
  have h0 := hf (4*B)
  have h1 := hf (2*B)
  have h2 := hf (4*B-1)
  have h3 := hf (6*B-1)
  rw [e0] at h0
  rw [even_step] at h1
  rw [e1] at h2
  rw [e2] at h3
  unfold difference
  rw [show 4*B-1+1 = 4*B by omega]
  omega

theorem profile_edge {f : ℕ → ℤ} (hf : Invariant f) (k : ℕ) :
    difference f (39+576*k) = f (10+144*k) - f (89+1296*k) := by
  have h := gate_edge hf (B := 10+144*k) (by omega)
  rw [show 4*(10+144*k)-1 = 39+576*k by omega,
    show 9*(10+144*k)-1 = 89+1296*k by omega] at h
  exact h

theorem gate_ofInvariant_iff {f : ℕ → ℤ} (hf : Invariant f)
    {B : ℕ} (hB : 0 < B) :
    (ofInvariant f hf).edge (4*B-1) = 0 ↔ f B = f (9*B-1) := by
  change difference f (4*B-1) = 0 ↔ _
  rw [gate_edge hf hB]
  omega

theorem gate_primitive_iff (D : BoundaryFlux) {B : ℕ} (hB : 0 < B) :
    D.edge (4*B-1) = 0 ↔ primitive D.edge B = primitive D.edge (9*B-1) := by
  have h := gate_edge (primitive_invariant D) hB
  rw [difference_primitive D] at h
  omega

/-- Unrestricted comparison problem, expressed entirely in edge variables. -/
def ProfileFlux : Prop := ∀ D : BoundaryFlux, ∀ k : ℕ, D.edge (39+576*k) = 0

def ProfilePredicate : Prop := ∀ P : ℕ → Prop,
  (∀ n, P n ↔ P (collatzStep n)) → ∀ k : ℕ, P (10+144*k) ↔ P (89+1296*k)

noncomputable def indicator (P : ℕ → Prop) (n : ℕ) : ℤ := by
  classical
  exact if P n then 1 else 0

theorem indicator_eq_iff (P : ℕ → Prop) (x y : ℕ) :
    indicator P x = indicator P y ↔ (P x ↔ P y) := by
  classical
  by_cases hx : P x <;> by_cases hy : P y <;> simp [indicator, hx, hy]

theorem indicator_invariant (P : ℕ → Prop)
    (hp : ∀ n, P n ↔ P (collatzStep n)) : Invariant (indicator P) := by
  intro n
  exact (indicator_eq_iff P _ _).mpr (hp n)

/-- A generic rank-safe interface. No rank membership facts are assumed
implicitly. The positive admitted parent and strict rank gate are explicit. -/
def RankedPredicateStep (S R : ℕ → Prop) (V : ℕ → ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (collatzStep n)) →
    ∀ B, 0 < B → S B → R B →
      (∀ c, 0 < c → c % 144 = 10 → V c < V B → (P c ↔ P (9*c-1))) →
      (P B ↔ P (9*B-1))

def RankedFluxStep (S R : ℕ → Prop) (V : ℕ → ℕ) : Prop :=
  ∀ D : BoundaryFlux, ∀ B, 0 < B → S B → R B →
    (∀ c, 0 < c → c % 144 = 10 → V c < V B → D.edge (4*c-1) = 0) →
    D.edge (4*B-1) = 0

/-- Exact translation of all-predicate rank obligations into linear
conservation plus zero-coordinate hypotheses, for ANY rank and residual. -/
theorem ranked_step_iff (S R : ℕ → Prop) (V : ℕ → ℕ) :
    RankedPredicateStep S R V ↔ RankedFluxStep S R V := by
  constructor
  · intro h D B pB hS hR below
    let f := primitive D.edge
    have hf : Invariant f := primitive_invariant D
    let P : ℕ → Prop := fun n => f n = f B
    have hp : ∀ n, P n ↔ P (collatzStep n) := by
      intro n
      change (f n = f B) ↔ (f (collatzStep n) = f B)
      rw [← hf n]
    have hbelow : ∀ c, 0 < c → c % 144 = 10 → V c < V B →
        (P c ↔ P (9*c-1)) := by
      intro c pc hc lt
      have e : f c = f (9*c-1) := (gate_primitive_iff D pc).mp (below c pc hc lt)
      change (f c = f B) ↔ (f (9*c-1) = f B)
      rw [e]
    have ht := (h P hp B pB hS hR hbelow).mp (show P B from rfl)
    change f (9*B-1) = f B at ht
    exact (gate_primitive_iff D pB).mpr ht.symm
  · intro h P hp B pB hS hR below
    let f := indicator P
    have hf : Invariant f := indicator_invariant P hp
    let D := ofInvariant f hf
    have hbelow : ∀ c, 0 < c → c % 144 = 10 → V c < V B →
        D.edge (4*c-1) = 0 := by
      intro c pc hc lt
      exact (gate_ofInvariant_iff hf pc).mpr
        ((indicator_eq_iff P _ _).mpr (below c pc hc lt))
    exact (indicator_eq_iff P _ _).mp
      ((gate_ofInvariant_iff hf pB).mp (h D B pB hS hR hbelow))

theorem profile_flux_iff : ProfilePredicate ↔ ProfileFlux := by
  constructor
  · intro h D k
    let f := primitive D.edge
    have hf : Invariant f := primitive_invariant D
    let P : ℕ → Prop := fun n => f n = f (10+144*k)
    have hp : ∀ n, P n ↔ P (collatzStep n) := by
      intro n
      change (f n = f (10+144*k)) ↔ (f (collatzStep n) = f (10+144*k))
      rw [← hf n]
    have eq := (h P hp k).mp (show P (10+144*k) from rfl)
    change f (89+1296*k) = f (10+144*k) at eq
    have e := profile_edge hf k
    change difference (primitive D.edge) (39+576*k) =
      f (10+144*k) - f (89+1296*k) at e
    rw [difference_primitive D] at e
    omega
  · intro h P hp k
    let f := indicator P
    have hf : Invariant f := indicator_invariant P hp
    have hz := h (ofInvariant f hf) k
    change difference f (39+576*k) = 0 at hz
    have e := profile_edge hf k
    apply (indicator_eq_iff P _ _).mp
    change f (10+144*k) = f (89+1296*k)
    omega

/-- A nonzero defect cannot be confined to finitely many indices:
dyadic conservation forces an unbounded branch of nonzero edges. -/
theorem nonzero_child (D : BoundaryFlux) {n : ℕ} (h : D.edge n ≠ 0) :
    D.edge (2*n) ≠ 0 ∨ D.edge (2*n+1) ≠ 0 := by
  by_cases h0 : D.edge (2*n) = 0
  · right
    intro h1
    have e := D.dyadic n
    omega
  · exact Or.inl h0

theorem arbitrarily_far_nonzero (D : BoundaryFlux) {n : ℕ}
    (pn : 0 < n) (hn : D.edge n ≠ 0) (N : ℕ) :
    ∃ m, N ≤ m ∧ 0 < m ∧ D.edge m ≠ 0 := by
  induction N with
  | zero => exact ⟨n, by omega, pn, hn⟩
  | succ N ih =>
    obtain ⟨m, hm, pm, nz⟩ := ih
    rcases nonzero_child D nz with h | h
    · exact ⟨2*m, by omega, by omega, h⟩
    · exact ⟨2*m+1, by omega, by omega, h⟩

private theorem invariant_iter {f : ℕ → ℤ} (hf : Invariant f) (i n : ℕ) :
    f n = f (collatzStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (hf n).trans (ih _)

theorem reachesOne_step_iff (n : ℕ) :
    reachesOne n ↔ reachesOne (collatzStep n) := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero =>
      have e : n = 1 := by simpa using hm
      subst n
      exact ⟨1, by decide⟩
    | succ m =>
      rw [Function.iterate_succ_apply] at hm
      exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m+1, by rw [Function.iterate_succ_apply, hm]⟩

/-- Index zero is excluded because zero is a separate fixed point. -/
def FluxRigidity : Prop := ∀ D : BoundaryFlux, ∀ n, 0 < n → D.edge n = 0

/-- Exact equivalent of the original Collatz conjecture, independent of
any external reduction. The reverse implication uses a 0/1-valued
primitive before normalization. This is not a proof of rigidity. -/
theorem collatz_iff_flux_rigidity : collatzConjecture ↔ FluxRigidity := by
  constructor
  · intro h D n pn
    obtain ⟨i, hi⟩ := h n pn
    obtain ⟨j, hj⟩ := h (n+1) (by omega)
    have h0 := invariant_iter (primitive_invariant D) i n
    have h1 := invariant_iter (primitive_invariant D) j (n+1)
    rw [hi] at h0
    rw [hj] at h1
    have e := primitive_step D.edge n
    omega
  · intro h n pn
    let f := indicator reachesOne
    have hf : Invariant f := indicator_invariant reachesOne reachesOne_step_iff
    let D := ofInvariant f hf
    have const : ∀ m : ℕ, f (m+1) = f 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hz := h D (m+1) (by omega)
        change difference f (m+1) = 0 at hz
        unfold difference at hz
        omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
    exact ((indicator_eq_iff reachesOne (m+1) 1).mp (const m)).mpr ⟨0, rfl⟩

end Collatz.Flux

#print axioms Collatz.Flux.ofInvariant
#print axioms Collatz.Flux.primitive_invariant
#print axioms Collatz.Flux.difference_primitive
#print axioms Collatz.Flux.primitive_difference
#print axioms Collatz.Flux.gate_edge
#print axioms Collatz.Flux.profile_edge
#print axioms Collatz.Flux.ranked_step_iff
#print axioms Collatz.Flux.profile_flux_iff
#print axioms Collatz.Flux.arbitrarily_far_nonzero
#print axioms Collatz.Flux.collatz_iff_flux_rigidity
