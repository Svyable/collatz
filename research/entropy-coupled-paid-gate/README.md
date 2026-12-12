# Entropy-coupled location-charged paid gate (EC-LCPG)

New attack definition, Dec 12 2026. **Finite arithmetic core only.
No Collatz / Residual11 / StepOn discharge is claimed.**

## Definition

Old gate: witness `c` pays for parent `B` iff `rank c < rank B`
(strict; equality unpaid). Rank ignores where the witness sits and
how much branching it carries. Couple both into one potential:

- `loc x` — location charge (residue/location-class cost, e.g.
  distance from the ray classes that already carry a license);
- `ent x` — entropy charge (sibling-preimage branching the gate
  must also cover);
- `Φ x = rank x + loc x + ent x`;
- **ECPaid(B, c)** iff `0 < c`, `admitted c`, and `Φ c < Φ B`.

## Proved (Lean, `Collatz/EntropyCoupledPaidGate.lean`, Mathlib-free)

- `crosses_cut` — paid witness is below the Φ-cut at `B`; `B` is not.
- `equality_unpaid` — Φ-equality never pays (strictness preserved,
  moved from rank to Φ). **Falsifier control.**
- `rank_eq_charge_drop_pays` — rank-equal witness pays on a strict
  charge drop: the genuinely new edge class crossing the old rank cut.
- `charge_drop_of_rank_eq_paid` — converse: no other way to pay at
  equal rank.
- `ray_only_reduces` — constant charge (ray situation) ⟹ EC-LCPG is
  exactly the old rank gate. **Ray-only falsifier: no gain on rays.**
- `ecPaid_of_oldPaid` / `oldPaid_of_ecPaid_charge_nondrop` — every
  genuinely new paid edge is paid for by a charge drop.
- `backward_no_buy` — paid forward never pays backward.
  **Backward-edge falsifier.**
- `barrier_of_cap` — uniform charge cap `K` ⟹ rank `≥ rank B + K`
  never pays; parent-charge inflation cannot game the gate.
- `barrier_sharp` — the constant `K` is best possible in general.
- `transport_of_license` — conditional label transport, pinning the
  exact shape of the unproved license.

Checker: `scripts/check_ecpg.py` (positive / falsifier / boundary
controls + exhaustive 9⁴ grid; explicit guards, `python3 -O` safe).

## NOT proved — the wall / next flip

That actual Residual11/StepOn survivors (the 193/222 never-ray,
diff≠2 population) admit `loc`/`ent` with a **uniform** cap `K` and
a strict charge drop at equal rank, **and** that the label predicate
is invariant under EC-paid gates. That uniform non-ray license is
the flip lemma. This package only pins the certificate format and
its finite consequences; a survivor census assigning concrete
`loc`/`ent` values and testing cap + drop is the next step, and a
single survivor with Φ-equality against every candidate parent
would falsify this formulation for that parent class.

Labels: definition + finite core **Lean-certified** (see PR for
build/axiom record); license **open**; no submission claim.
