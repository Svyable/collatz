/-!
# Entropy-coupled location-charged paid gate (EC-LCPG)

New attack definition, Dec 12 2026. Finite arithmetic core only.
No Collatz, Residual11, or StepOn discharge is claimed.

## Idea

The old rank-paid gate pays a witness `c` for a parent `B` iff
`rank c < rank B` (strict; equality is unpaid). Rank alone ignores
*where* the witness sits and *how much branching* it carries. Two
extra charges are coupled into one augmented potential:

* `loc x` — location charge: cost of the residue/location class of `x`
  (e.g. distance from the ray classes that already have a license);
* `ent x` — entropy charge: branching cost of `x`
  (e.g. number of sibling preimage branches the gate must also cover).

`Φ x = rank x + loc x + ent x`, and the gate pays iff `Φ c < Φ B`
(strictly). Consequences, all proved below:

* rank-equal witnesses can pay, but only on a strict charge drop
  (`rank_eq_charge_drop_pays`) — this is the genuinely new edge class
  crossing the old rank cut;
* potential-equality never pays (`equality_unpaid`) — the strictness
  discipline is preserved, moved from rank to Φ;
* on a ray where the charge is constant, EC-LCPG collapses exactly to
  the old rank gate (`ray_only_reduces`) — ray-only data buys nothing;
* the gate is asymmetric (`backward_no_buy`): a paid forward edge
  never pays backward, matching the undirected-graph warning;
* under a uniform charge cap `K`, a witness at rank `≥ rank B + K`
  can never pay (`barrier_of_cap`) — the charge cannot be gamed by
  inflating the parent's charge without bound.

## What is NOT proved (the wall)

That actual Residual11/StepOn survivors admit `loc`/`ent` with a
uniform cap `K` and a strict charge drop at equal rank, and that the
label predicate is invariant under EC-paid gates. That uniform
non-ray license is exactly the flip lemma; this file only pins the
certificate format and its finite arithmetic consequences.
-/

namespace Collatz.EntropyCoupledPaidGate

/-- Location-plus-entropy charge of a vertex. -/
def charge (loc ent : Nat → Nat) (x : Nat) : Nat := loc x + ent x

/-- Augmented potential `Φ x = rank x + loc x + ent x`. -/
def potential (rank loc ent : Nat → Nat) (x : Nat) : Nat :=
  rank x + loc x + ent x

/-- Entropy-coupled paid gate: witness `c` pays for parent `B` iff it
is positive, admitted, and strictly below `B` in augmented potential. -/
def ECPaid (admitted : Nat → Prop) (rank loc ent : Nat → Nat) (B c : Nat) : Prop :=
  0 < c ∧ admitted c ∧ potential rank loc ent c < potential rank loc ent B

/-- The gate relation on vertices, in the `c ↦ 9c - 1` shape of the
existing rank-paid gate (`Collatz.PaidConnectivity.Paid`). -/
def Gate (admitted : Nat → Prop) (rank loc ent : Nat → Nat) (B x y : Nat) : Prop :=
  ∃ c, ECPaid admitted rank loc ent B c ∧ x = c ∧ y = 9 * c - 1

/-- The below-cut side of the separating cut at parent `B`. -/
def Below (rank loc ent : Nat → Nat) (B x : Nat) : Prop :=
  potential rank loc ent x < potential rank loc ent B

/-- A paid gate crosses the cut: witness below, parent not below itself. -/
theorem crosses_cut {admitted : Nat → Prop} {rank loc ent : Nat → Nat} {B c : Nat}
    (h : ECPaid admitted rank loc ent B c) :
    Below rank loc ent B c ∧ ¬ Below rank loc ent B B :=
  ⟨h.2.2, fun hb => Nat.lt_irrefl _ hb⟩

/-- Falsifier (equality unpaid): potential-equality never pays,
whatever the rank/charge split producing it. -/
theorem equality_unpaid {admitted : Nat → Prop} {rank loc ent : Nat → Nat} {B c : Nat}
    (h : potential rank loc ent c = potential rank loc ent B) :
    ¬ ECPaid admitted rank loc ent B c :=
  fun hp => Nat.lt_irrefl _ (h ▸ hp.2.2)

/-- The new edge class: a rank-equal witness pays iff its charge
strictly drops. This crosses the old rank cut, where equality is unpaid. -/
theorem rank_eq_charge_drop_pays {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c : Nat} (hc : 0 < c) (ha : admitted c)
    (hr : rank c = rank B) (hch : charge loc ent c < charge loc ent B) :
    ECPaid admitted rank loc ent B c := by
  refine ⟨hc, ha, ?_⟩
  unfold potential charge at *
  omega

/-- Conversely, a rank-equal paid witness must have a strict charge
drop: there is no other way to pay at equal rank. -/
theorem charge_drop_of_rank_eq_paid {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c : Nat} (h : ECPaid admitted rank loc ent B c) (hr : rank c = rank B) :
    charge loc ent c < charge loc ent B := by
  have := h.2.2
  unfold potential charge at *
  omega

/-- Falsifier (ray-only): where the charge is constant between witness
and parent — the ray situation — EC-LCPG is exactly the old rank gate.
No new crossing is bought on ray-only data. -/
theorem ray_only_reduces {admitted : Nat → Prop} {rank loc ent : Nat → Nat} {B c : Nat}
    (hc : 0 < c) (ha : admitted c)
    (hch : charge loc ent c = charge loc ent B) :
    ECPaid admitted rank loc ent B c ↔ rank c < rank B := by
  unfold ECPaid potential charge at *
  constructor
  · intro h; omega
  · intro h; exact ⟨hc, ha, by omega⟩

/-- Old rank payment plus non-increasing charge still pays: EC-LCPG
extends, and does not lose, the old gate on charge-monotone witnesses. -/
theorem ecPaid_of_oldPaid {admitted : Nat → Prop} {rank loc ent : Nat → Nat} {B c : Nat}
    (hc : 0 < c) (ha : admitted c) (hr : rank c < rank B)
    (hch : charge loc ent c ≤ charge loc ent B) :
    ECPaid admitted rank loc ent B c := by
  refine ⟨hc, ha, ?_⟩
  unfold potential charge at *
  omega

/-- If the witness charge does not drop, EC payment implies old rank
payment: every genuinely new paid edge is paid for by a charge drop. -/
theorem oldPaid_of_ecPaid_charge_nondrop {admitted : Nat → Prop}
    {rank loc ent : Nat → Nat} {B c : Nat}
    (h : ECPaid admitted rank loc ent B c)
    (hch : charge loc ent B ≤ charge loc ent c) :
    rank c < rank B := by
  have := h.2.2
  unfold potential charge at *
  omega

/-- Falsifier (backward edge): a paid forward gate never pays backward.
The augmented potential is a strict order, so the backward comparison
buys nothing — a new crossing must be a genuinely new forward edge. -/
theorem backward_no_buy {admitted : Nat → Prop} {rank loc ent : Nat → Nat} {B c : Nat}
    (h : ECPaid admitted rank loc ent B c) :
    ¬ ECPaid admitted rank loc ent c B :=
  fun hb => Nat.lt_asymm h.2.2 hb.2.2

/-- Boundary/barrier: under a uniform charge cap `K` (both charges
`≤ K`), a witness at rank at least `rank B + K` can never pay.
Inflating the parent's charge is capped, so the gate cannot be gamed;
the cap is a load-bearing hypothesis, not decoration. -/
theorem barrier_of_cap {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c K : Nat}
    (hB : charge loc ent B ≤ K)
    (hr : rank B + K ≤ rank c) :
    ¬ ECPaid admitted rank loc ent B c := by
  intro h
  have := h.2.2
  unfold potential charge at *
  omega

/-- Sharpness of the barrier boundary: at rank exactly `rank B + K - 1`
with maximal parent charge and zero witness charge, payment is
arithmetically possible — the barrier constant `K` cannot be lowered
in general. (Witness/parent charges are hypotheses, not data.) -/
theorem barrier_sharp {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c K : Nat} (hc : 0 < c) (ha : admitted c) (_hK : 0 < K)
    (hB : charge loc ent B = K) (hc0 : charge loc ent c = 0)
    (hr : rank c + 1 = rank B + K) :
    ECPaid admitted rank loc ent B c := by
  refine ⟨hc, ha, ?_⟩
  unfold potential charge at *
  omega

/-- Label-transport shape (conditional): IF a label predicate is
invariant under every EC-paid gate for parent `B` — the unproved
uniform non-ray license — THEN it transports across the gate edge.
This pins the license's exact shape; it does not discharge it. -/
theorem transport_of_license {admitted : Nat → Prop} {rank loc ent : Nat → Nat}
    {B c : Nat} {P : Nat → Prop}
    (license : ∀ d, ECPaid admitted rank loc ent B d → (P d ↔ P (9 * d - 1)))
    (h : ECPaid admitted rank loc ent B c) :
    P c ↔ P (9 * c - 1) :=
  license c h

/-- Concrete positive control: rank-equal (`5 = 5`), charge drop
`0 < 2`, pays. The old rank gate would refuse this witness. -/
example :
    ECPaid (fun _ => True) (fun _ => 5)
      (fun x => if x = 2 then 2 else 0) (fun _ => 0) 2 1 :=
  ⟨by omega, trivial, by unfold potential; decide⟩

/-- Concrete falsifier: rank-equal and charge-equal (Φ-equality)
does not pay. -/
example :
    ¬ ECPaid (fun _ => True) (fun _ => 5) (fun _ => 0) (fun _ => 0) 2 1 :=
  equality_unpaid rfl

#print axioms crosses_cut
#print axioms equality_unpaid
#print axioms rank_eq_charge_drop_pays
#print axioms charge_drop_of_rank_eq_paid
#print axioms ray_only_reduces
#print axioms ecPaid_of_oldPaid
#print axioms oldPaid_of_ecPaid_charge_nondrop
#print axioms backward_no_buy
#print axioms barrier_of_cap
#print axioms barrier_sharp
#print axioms transport_of_license

end Collatz.EntropyCoupledPaidGate
