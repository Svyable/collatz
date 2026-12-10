# STRICT-LEDGER.md — one strict Residual11 reduction (M1, j = 72)

Collatz milestone 3, pass 1 of Sven's 2–3 focused passes. One family,
one theorem — not more charts.

## Verdict: CERTIFIED STRICT REDUCTION

The live Residual11 parent `B = 334954` (M1, `j = 72`) reduces to the
strictly smaller live parent `B₀ = 31402`, with the sparse rank strictly
decreasing. Lean exit 0, zero sorry/admit, standard axioms only
(see Evidence below). The Residual11 status of `B` is Lean-certified too
(`test4 = false` by a faithful port, Class11 false by arithmetic) — not
merely replay-certified.

## The chosen bridge (all numbers verified — see `replay.py`)

| Item | Value |
|---|---|
| Parent `B` | `334954 = 10 + 144·2326 = 3178 + 4608·72` (M1, `j = 72`) |
| Smaller parent `B₀` | `31402 = 298 + 432·72` |
| Meeting | `T⁵(334954) = 31402`, exactly 5 shortcut steps: `334954 → 167477 → 251216 → 125608 → 62804 → 31402` |
| `B ∈ S` witness | ray 4 `(21735, 13824, 55018, 34992)`, `t = 8`: `55018 + 34992·8 = 334954`; source `21735 + 13824·8 = 132327` survives (`drops = False`) |
| `B₀ ∈ S` witness | ray 0 `(615, 576, 154, 144)`, `t = 217`: `154 + 144·217 = 31402`; source `615 + 576·217 = 125607` survives (`drops = False`) |
| Rank | `V(B₀) = 31402 < 334954 = V(B)` (both in `S`, so `V` is the identity on both) |
| Residual11(`B`) | `test4 = False` (every part False — see below); Class11 False (`k = 2326`, `2326 ≢ 12374 mod 19683`) |
| `test4` parts | `fcB = fcHi = bkB = bkHi = improved = short_hi = extended = pair = full = False` |
| Why `test4` is cheap here | sweep bound `B / 196609 = 1`: the only paid label is `y = 1`, whose orbit is `{1, 2}`; no arm is ever paid |

Uniform family identity (bonus, recorded — **not** proved in Lean):
`T⁵(3178 + 4608j) = 298 + 432j` for ALL `j` (parity pattern
even, odd, even, even, even — `j`-independent; 13 spot `j`'s checked in
`replay.py`). Payment (`B₀ ∈ S`) holds at 8 of the 26 hitting `j`'s:
`72, 144, 285, 336, 801, 813, 1773, 1936`. `j = 72` is the smallest —
that is why it is the pick.

## Main theorem (exact statement, `StrictResidual11.lean`)

```lean
theorem strict_residual11_m1_j72 :
    (ReachesOne 334954 ↔ ReachesOne 31402) ∧ V 31402 < V 334954
```

i.e. `Term(parent)` from `Term(smaller parent)` with the rank strictly
decreasing. Supporting theorems in the same file: `meeting_334954`
(`run 5 334954 = run 0 31402`), `inS_334954`, `inS_31402`, `V_31402`,
`V_334954`, `rank_decrease`, and `residual11_334954`
(`test4 334954 = false ∧ (334954 - 10) / 144 % 19683 ≠ 12374`).

## Selection ranking (why j = 72, why nothing else)

1. **M1 j = 72 — CHOSEN.** Explicit 5-step meeting, both endpoints in
   `S` with explicit ray witnesses, smallest numbers, smallest paying
   `j`. Certifiability dominates: every fact needed is a short `decide`
   or an explicit index lookup.
2. **M1 other paying j's (144, 285, 336, 801, 813, 1773, 1936) — same
   shape, larger numbers.** Backup bridges if `j = 72` ever needed a
   second witness; not certified here (one family, one theorem).
3. **M1 non-paying hitting j's (18 of 26) — no payment.** `B ∈ S`
   but `B₀ ∉ S`; the rank cannot be paid by the smaller parent.
4. **M10 strip charts — not scanned for payment.** `j = 72` already
   dominates on certifiability; the M10 payment scan is an open check,
   not a blocker.

## Verdicts on the alternatives (verified — not re-litigated)

- **Atlas x-arm charts #0, #8, #23, #24: DISQUALIFIED.** Exact modular
  obstruction, code-verified exhaustively over `t mod 144`: no `t`
  gives `B ≡ 10` and smaller `≡ 10 (mod 144)`, so the smaller
  equivalent is never in `S`; and `m / B ≥ 1/2` rules out the
  `1769481`-factor payment. The M14 atlas (95 declarations,
  Lean-certified) hits the frontier but can never pay — recorded here
  as a verdict, not a target.
- **Atlas y-arm charts #2, #5, #14, #16: WRONG DIRECTION.** They give
  a LARGER equivalent for the hit `B` — a descent in the wrong direction.
- **Profile214 rows (98 hitting): WRONG DIRECTION.** Each row is
  `T^t(B) = T^t(9B−1)`, the gate to a LARGER partner, not a descent.
- **M1 certified-5 (j = 640, 741, 873, 984, 1014): NO PAYMENT.**
  `B ∈ S` but `B₀ ∉ S` at all five (the `j = 640` falsification
  generalizes).

## Evidence standard

- `lean -DwarningAsError=true StrictResidual11.lean` under Lean
  4.35.0-rc2: **exit 0** (~67 s; the vendored 18,822-ray table dominates).
  Zero `sorry` / `admit` (grep-checked in `verify.sh`).
- `#print axioms` verbatim (13 declarations):
  - `run_add`: `[propext]`
  - `ones_after_even`, `meeting_transfer`, `inS_334954`, `inS_31402`,
    `V_31402`, `V_334954`, `rank_decrease`,
    `strict_residual11_m1_j72`: `[propext, Quot.sound]`
  - `ray4_mem`, `ray0_mem`: `[propext]`
  - `meeting_334954`, `residual11_334954`: no axioms
  - Standard axioms only; no `sorryAx`, no `Classical.choice` needed.
- `replay.py` (stdlib only): **all 22 checks PASS** — decode + SHA-256,
  vendored-table equality, both S-witnesses, orbit, rank, `test4` parts,
  Class11, uniform identity spot checks, the 8 paying `j`'s.
- `verify.sh` runs all of the above in one command.

## Definitions (faithfulness notes)

- `S(c)`: `∃` ray in the vendored 18,822-ray table, `∃ t`,
  `c = b + d·t ∧ survives(n + s·t)`. The table is the decoded output of
  `TriplingMersenneSupport.lean` via the m6 `decode`; decoded tuples
  SHA-256 `43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5`
  (re-verified by `replay.py` and `generate_rays.py`). The table is
  vendored in full (38 chunks of 500 rays) so `S` is the true sparse
  set, not a two-ray restriction; proofs unfold only rays 0 and 4, by
  explicit index lookup (`List.mem_of_getElem?`).
- `survives` / `drops`: port of `m6.drops` — drop below `n` within
  `bit_length(n) + 1` steps (`Nat.log2 n + 2` checks).
- `V(x)`: `x` if `x ∈ S` else `1769481·x`.
- `test4` / `forwardCheck` / `bank` / `paidReaches`: faithful ports of
  the m6 `test4` replay (`min_y_sweep` at depth 31). `T`, `run`,
  `ReachesOne`, `meeting_transfer`: M14 pattern.
- What is NOT claimed: this does not prove Collatz, and it proves
  nothing about any other parent. One family, one theorem.

## Files

- `StrictResidual11.lean` — the certified file (core-only: `import Init,
  Std.Tactic`; Lean 4.35.0-rc2; see `lean-toolchain`).
- `generate_rays.py` — regenerates the vendored table from
  `TriplingMersenneSupport.lean` (idempotent; asserts SHA-256).
- `replay.py` — stdlib-only independent replay (22 checks).
- `verify.sh` — Lean check + axiom audit + sorry scan + replay.
- `STRICT-LEDGER.md` — this file.

## Landing

Draft PR on `Svyable/collatz`, branch `research/strict-residual11-m1-j72`.
Do NOT merge. No Palomar, no upstream formal-conjectures, no touch to
PRs #41 / #46 / #48.
