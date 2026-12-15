# Lemma D final assembly + orbit-join telescope

Date: 2026-12-11. Author: Muse (subagent, for Sven).

## Verdict

1. **Lemma D final assembly is Lean-certified end-to-end for an
   abstract finite ray family** (`LemmaDFinal.lean`, core-only,
   imports vendored `LemmaDCore`/`LemmaDSteps` from the merged
   PR #86 packet, exit 0, standard axioms, zero sorry):
   - `blockCount_le`: per-block bound in closed form,
     `blockCount A P J T ≤ 625 * 29^(J/5)` (weight
     `3^(3J/5)2^(J-3J/5) ≥ 108^(J/5)`, `5^J ≤ 625·3125^(J/5)`,
     `3125 ≤ 29·108`).
   - `rayCount_le`: dyadic block sum,
     `rayCount A P r ≤ 1 + (5r + (A+P) + 1)·625·29^(r + (A+P))`
     (each surviving parameter with positive source lies in one
     dyadic block `J ≤ 5r + (A+P)`; the `+1` is the zero source).
   - `rayCount_density`: density zero along any ray, integer form —
     for every `R`, eventually `R * rayCount A P r < 32^r`
     (growth lemma `growth_poly_all`: `2A ≤ B` implies
     `C(D+1)A^D < B^D` eventually, applied at blocks of 8 with
     `2·29^8 ≤ 32^8` by `decide`).
   - `finite_ray_union_no_ap`: a finite union of ray label sets
     `{b i + d i·t : survives (n i + s i·t)}`, `i < R`, `s i, d i > 0`,
     contains **no infinite arithmetic progression** `c + M·k`,
     `M > 0` (counting pigeonhole: hits per ray bounded by
     surviving-parameter count, uniform density over the family).
   - `finite_ray_union_not_periodic`: hence a nonempty such union
     is **not `M`-periodic for any `M > 0`**.
   This closes the assembly residual named in PR #86 / OVERNIGHT6
   (geometric block sum + finite union) as mathematics and as Lean,
   for the abstract family. Exact residual that travels: identifying
   the abstract family `i < R` with the vendored 18,822-ray table in
   `PaidMach.lean` (and upstream `sparse`) is the landing-time check,
   same caveat as every earlier packet; the table instantiation
   itself (decoding 18,822 rays into `n s b d : Nat → Nat` with
   `s i, d i > 0`) is not formalized here. No claim about Collatz.
2. **Orbit-join telescope formalized** (`OrbitJoin.lean`, core-only,
   exit 0, axioms `[propext, Quot.sound]`):
   - `exact_orbit_join`: transporting a ray of stride
     `(u·2^v)·2^J` (valuation `J+v`) by the exact orbit segment
     `run J` gives stride `2^v·(u·3^o)` (valuation `v`); clock
     offset `v - (J+v) = -J`, exactly the difference of stride
     valuations. (`shift_multiple`: shifting by any multiple of
     `2^J` preserves odd count, shifts `run J` by that multiple of
     `3^o`.)
   - `pathOffset_eq` / `pathOffset_cycle` /
     `pathOffset_route_independent`: stacked pure orbit joins
     telescope — total offset depends only on endpoint valuations;
     cycles net `0`; two routes between the same endpoints have
     equal net offset whatever intermediate strides they use.
     **Pure orbit joins cannot buy net asynchrony** (Profile214
     arms): an intermediate stride can help *find* a route
     (existence of a legal word), never change the net offset.
   - Exact label: a rank-paid comparison is a **different edge
     type**, not a pure orbit join and not bounded by this identity.
     It must enter the graph as its own edge with its own rank
     license; this packet neither constructs nor rules out one.

## Method stack (jobs, not names)

- **NT** (arithmetic): legal orbit edges are exact affine transports;
  stride valuation arithmetic `J+v → v` is the clock.
- **DS** (dynamics): `run J` certifies the transport; odd count `o`
  is the dynamical data entering the image stride `u·3^o`.
- **CO** (graph): joins are edges, routes are paths; telescope =
  path offset is a potential difference, so the pure-orbit graph has
  no negative/positive cycle to exploit — the cut question is where
  a *paid* edge can cross, not how many pure joins stack.
- **LO** (logic): paid edges need their own license (rank strictly
  below parent); the telescope identity licenses nothing paid.
- **OC** (optimization): objective is lowest maximum rank along a
  route; probability/heuristics choose *which cut to investigate*,
  they do not count as crossed. A crossed cut is a certified
  rank-paid edge, full stop.

## Bridge intersections

arXiv categories NT × DS × CO × LO × OC; MSC 11B83 (special
sequences / Collatz-type), 37P20 (arithmetic dynamics), 11N37
(asymptotic density of arithmetic sets). Lemma D is the NT×11N37
density face; orbit-join telescope is the DS×CO potential face;
paid-edge licensing is the LO face; cut selection is OC. The bridge
lemma between faces is exact: density zero kills periodic/AP
templates (NT→CO: no periodic trap in the ray union), telescope
kills pure-orbit asynchrony (DS→CO: no cycle gain), so any further
progress must be a genuinely new paid edge (LO) chosen at the right
cut (OC) — not more stacking.

## Verification

`verify.sh` compiles `LemmaDCore → LemmaDSteps → LemmaDFinal` and
`OrbitJoin`, all `-DwarningAsError=true`, checks no `sorryAx` in
axiom audits. Lean 4.35.0-rc2. Axioms: `rayCount_density`,
`finite_ray_union_no_ap`, `finite_ray_union_not_periodic`:
`[propext, Classical.choice, Quot.sound]`; `pathOffset_eq`,
`pathOffset_cycle`, `exact_orbit_join`,
`exact_orbit_join_offset`: `[propext, Quot.sound]`.

## Next flip

Landing instantiation: decode the 18,822-ray table into the abstract
family (or prove `inS c = true → RayUnion 18822 n s b d c` against
the vendored `PaidMach`), turning `finite_ray_union_not_periodic`
into `S` not periodic for the mirror `S` verbatim; then the usual
upstream identification check. On the graph side: one certified
rank-paid edge crossing the current separating cut — the telescope
says no pure-orbit stacking substitutes for it.
