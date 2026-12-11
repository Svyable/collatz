import Collatz.PaidConnectivity

/-! A rank-safe fingerprint of a live profile parent. The fingerprint is a
pair of representatives of ordinary orbit components, not an application
of a Sidon container theorem. No density or small-container bound is asserted. -/
namespace Collatz.LiveParentFingerprint

open PaidConnectivity

abbrev Ordinary := Reach collatzStep (fun _ _ => False)

def upper (B : ℕ) : ℕ := 9*B-1

def key (f : ℕ → ℕ) (B : ℕ) : ℕ × ℕ :=
  if f B ≤ f (upper B) then (f B, f (upper B))
  else (f (upper B), f B)

def Representatives (f : ℕ → ℕ) : Prop :=
  ∀ x, Ordinary x (f x)

def Critical (live : ℕ → Prop) (f : ℕ → ℕ) (B : ℕ) : Prop :=
  live B ∧ f B ≠ f (upper B) ∧
    ∀ C, live C → key f C = key f B → B ≤ C

theorem key_collision {f : ℕ → ℕ} {B C : ℕ} (h : key f B = key f C) :
    (f B = f C ∧ f (upper B) = f (upper C)) ∨
    (f B = f (upper C) ∧ f (upper B) = f C) := by
  unfold key at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

private theorem rep_label {f : ℕ → ℕ} (hf : Representatives f)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (collatzStep x)) (x : ℕ) :
    P x ↔ P (f x) :=
  PaidConnectivity.sound hp (fun _ _ h => False.elim h) (hf x)

theorem diagonal_paid {f : ℕ → ℕ} (hf : Representatives f)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (collatzStep x))
    {B : ℕ} (h : f B = f (upper B)) : P B ↔ P (upper B) := by
  have l := rep_label hf hp B
  rw [h] at l
  exact l.trans (rep_label hf hp (upper B)).symm

/-- The two arms may cross. Equal fingerprints transport comparisons,
not absolute label values, and do not require any global termination. -/
theorem collision_transport {f : ℕ → ℕ} (hf : Representatives f)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (collatzStep x))
    {B C : ℕ} (h : key f B = key f C) :
    (P B ↔ P (upper B)) ↔ (P C ↔ P (upper C)) := by
  have l := rep_label hf hp B
  have r := rep_label hf hp (upper B)
  have lc := rep_label hf hp C
  have rc := rep_label hf hp (upper C)
  rcases key_collision h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a] at l
    rw [b] at r
    exact iff_congr (l.trans lc.symm) (r.trans rc.symm)
  · rw [a] at l
    rw [b] at r
    exact (iff_congr (l.trans rc.symm) (r.trans lc.symm)).trans
      ⟨Iff.symm,Iff.symm⟩

theorem critical_key_injective {live : ℕ → Prop} {f : ℕ → ℕ}
    {B C : ℕ} (hb : Critical live f B) (hc : Critical live f C)
    (eq : key f B = key f C) : B = C :=
  Nat.le_antisymm (hb.2.2 C hc.1 eq.symm) (hc.2.2 B hb.1 eq)

/-- Exact exclusion against the ORIGINAL wallet, assuming live parents
are paid in increasing numerical order (as with V on S). -/
theorem noncritical_paid {live : ℕ → Prop} {f : ℕ → ℕ}
    (hf : Representatives f) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (collatzStep x)) {B : ℕ}
    (hb : live B) (hn : ¬ Critical live f B)
    (below : ∀ C, live C → C < B → (P C ↔ P (upper C))) :
    P B ↔ P (upper B) := by
  classical
  by_cases hd : f B = f (upper B)
  · exact diagonal_paid hf hp hd
  · have ex : ∃ C, live C ∧ key f C = key f B ∧ C < B := by
      by_contra h
      apply hn
      refine ⟨hb,hd,?_⟩
      intro C hc eq
      by_contra nle
      exact h ⟨C,hc,eq,by omega⟩
    obtain ⟨C,hc,eq,lt⟩ := ex
    exact (collision_transport hf hp eq).mp (below C hc lt)

/-- Any finite enumeration of live parents contains at most one critical
parent per key. This is an injective encoding; no nontrivial bound on the
key space is assumed. -/
theorem critical_count {live : ℕ → Prop} {f : ℕ → ℕ}
    (s : Finset ℕ) (hs : ∀ B ∈ s, Critical live f B) :
    s.card = (s.image (key f)).card := by
  symm
  apply Finset.card_image_iff.mpr
  intro a ha b hb eq
  exact critical_key_injective (hs a ha) (hs b hb) eq

#print axioms key_collision
#print axioms diagonal_paid
#print axioms collision_transport
#print axioms critical_key_injective
#print axioms noncritical_paid
#print axioms critical_count

end Collatz.LiveParentFingerprint
