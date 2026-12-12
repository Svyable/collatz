/- Non-ray license wall, exact quantifier form.
   Ray license = one clock k works for every residue r: ∃k ∀r, P r k.
   Non-ray license = each residue has its own clock: ∀r ∃k, P r k.
   The second does NOT imply the first (finite falsifier below), so the
   193/222 never-ray survivors cannot be discharged by any argument that
   secretly uniformizes the clock; a genuine non-ray theorem must carry
   r-dependent clocks through the rank payment. No Collatz claim. -/
namespace NonRay

theorem ray_imp_nonray {α β : Type} {P : α → β → Prop}
    (h : ∃ k, ∀ r, P r k) : ∀ r, ∃ k, P r k := fun r => ⟨h.choose, h.choose_spec r⟩

/-- Falsifier: per-residue clocks exist, no uniform clock. P r k := (k = r). -/
theorem nonray_not_ray : ¬ ((∀ r : Nat, ∃ k : Nat, k = r) →
    ∃ k : Nat, ∀ r : Nat, k = r) := by
  intro h
  obtain ⟨k, hk⟩ := h (fun r => ⟨r, rfl⟩)
  have h1 := hk k
  have h2 := hk (k + 1)
  omega

/-- Bounded residues DO uniformize by max clock only if P is monotone in k;
    without monotonicity even two residues defeat uniformity. -/
theorem two_residue_falsifier :
    (∀ r : Bool, ∃ k : Nat, (r = true ↔ k = 1)) ∧
    ¬ ∃ k : Nat, ∀ r : Bool, (r = true ↔ k = 1) := by
  constructor
  · intro r; cases r
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨k, hk⟩
    have ht := (hk true).mp rfl
    have hf := (hk false).mpr ht
    exact Bool.false_ne_true hf

/-- Positive control: monotone P + finite residues uniformizes (max clock). -/
theorem uniformize_mono {P : Bool → Nat → Prop}
    (hmono : ∀ r k, P r k → P r (k + 1)) (h : ∀ r, ∃ k, P r k) :
    ∃ k, ∀ r, P r k := by
  obtain ⟨k1, hk1⟩ := h true
  obtain ⟨k2, hk2⟩ := h false
  refine ⟨k1 + k2, fun r => ?_⟩
  cases r
  · -- false: lift k2 to k1+k2
    induction k1 with
    | zero => simpa using hk2
    | succ n ih => exact hmono false _ (by simpa [Nat.add_succ] using ih)
  · induction k2 with
    | zero => simpa using hk1
    | succ n ih => exact hmono true _ (by simpa [Nat.add_succ, Nat.succ_add] using ih)

end NonRay
#print axioms NonRay.nonray_not_ray
#print axioms NonRay.uniformize_mono
