# Backward Method 13 — Energy method / defect rigidity

2026-12-10. Backward/inverse sweep burner. Follow-up to PR #26
(`research/defect-geometry-20261210`, head `e6b9d69`):
`research/DEFECT-RIGIDITY-QUANTITATIVE.md` (quantitative rigidity
theorem + defect-birth reduction) and `research/DEFECT-GEOMETRY.md`
(defect-field presentation). This note specs the energy inequality,
certifies the rigidity/conservation core in Lean, attacks the
inequality from binary subdivision + ternary transport, and names the
exact obstruction. No Palomar submission, no Collatz claim.

**Verdict: OPEN with the exact obstruction.** The energy inequality
is equivalent to Collatz given the rigidity theorem (certified
conditionally in Lean), and it cannot be derived from binary
subdivision + ternary transport: those laws are exactly conservative
(no loss term) and parity-only with exponentially inflating weights.
The missing ingredient must distinguish the termination indicator
from an arbitrary invariant label — i.e. genuine orbit dynamics.
See §3–§4.

## 1. Spec — the energy inequality (E)

Work with the shortcut map `T(n) = n/2` (`n` even), `(3n+1)/2`
(`n` odd), and a label `p : ℕ₊ → Bool` invariant under `T`
(`p(2n) = p(n)`, `p(2n+1) = p(3n+2)`). The termination indicator
(`p(n) = 1` iff `n` reaches `1`) is one such label.

Definitions (all as in PR #26 §1/§4, now pinned in Lean
`Collatz/DefectRigidity.lean`):

- boundary defect `d(n) = 1` iff `p(n) ≠ p(n+1)`, else `0`;
- level variation `V_k = Σ_{2^k ≤ n < 2^{k+1}} d(n)` (ordinary integer count);
- defect birth `β(n) = 1` iff `p(n) = p(n+1) ≠ p(3n+2)`, else `0`;
- level births `Z_k = Σ_{2^k ≤ n < 2^{k+1}} β(n)`;
- harmonic birth energy `B(p) = Σ_{k≥0} Z_k/(k+1) ∈ [0, +∞]`;
- weighted variation energy `W(p) = Σ_{k≥1} V_k/k² ∈ [0, +∞]`.

**Energy inequality (E) — the target.** For the termination
indicator `p`,

    B(p) = Σ_{k≥0} Z_k/(k+1) < ∞.

Equivalently (by the certified harmonic comparison,
`varEnergy_le_four_mul_birthEnergy` plus the reverse comparison,
which is the same computation with the inner sum bounded below by
`1/(k+1)`):

    W(p) = Σ_{k≥1} V_k/k² < ∞,

and equivalently `V_k = o(k)` in the summable sense
(`Σ (V_k/k)·(1/k) < ∞`). A sufficient condition is `Z_k = 0`
eventually; a bound on cumulative births sublinear in `k` also
suffices (PR #26 §4). None of these is proved here.

**Status of (E).** OPEN. It is the analytic form of Collatz: by
the conditional theorem certified below
(`collatz_iff_birthEnergy_bounded`), (E) for the termination
indicator holds iff every positive integer reaches `1`, *given*
the rigidity lower bound. The rigidity lower bound itself
(`limsup V_k/k ≥ |J|/14` on every nonempty open arc `J`, PR #26
§3) is a written proof, not yet Lean-certified; in Lean it is an
explicit hypothesis (`RigidityLowerBound`), never asserted.

**PDE-style form.** Write the cumulative birth energy
`ℰ_K = Σ_{k≤K} Z_k/(k+1)` and the transport flux through the
ternary image `Φ_K` (births whose image `3n+2` exits level `k+1`).
Subdivision gives the exact balance `dℰ/dk = Z_k/(k+1) ≥ 0` with
no dissipation term. An inequality of the form

    ℰ_K ≤ C + θ · (transport influx),   θ < 1,

or `Z_k ≤ θ · (variation on a fixed finite union of coarser arcs)`
with `θ < 1/2`, would prevent sustained creation. No such
inequality is derived here; §3 shows why the available laws cannot
produce one.

## 2. What is Lean-certified

`Collatz/DefectRigidity.lean` (imported from `Collatz.lean`;
`#print axioms` lines in the file; audit entries added to
`.github/workflows/verify.yml`):

- (a) `local_identity`: `d(2n) + d(2n+1) = d(n) + 2·β(n)` for `n ≥ 1`
  — 8-case check on the three labels.
- (b) `conservation`: `V_{k+1} = V_k + 2·Z_k`;
  `varLevel_eq_two_mul_sum_birth`: `V_k = 2·Σ_{j<k} Z_j`;
  `varLevel_mono`: `V` nondecreasing.
- (c) `varEnergy_le_four_mul_birthEnergy`:
  `Σ_{1≤i≤N} V_i/i² ≤ 4·Σ_{k<N} Z_k/(k+1)` for all `N`, proved by
  induction with the potential `E_N + 4/(N+1)·C_N ≤ 4·S_N`
  (`varEnergy_add_le`), where `C_N = Σ_{k<N} Z_k`; the step is the
  coefficient inequality `2/(N+1)² + 4/(N+2) ≤ 4/(N+1)`
  (`key_coeff_le`, `potential_step`).
- (d) `block_lower`: a block `[k, 2k)` contributes `≥ 1/112` to the
  variation energy when `V_k ≥ k/28`; `varEnergy_unbounded`:
  under `RigidityLowerBound`, the variation energy is unbounded;
  `const_of_birthEnergy_bounded`: bounded birth energy + rigidity
  forces the label constant;
  `collatz_iff_birthEnergy_bounded`: for the termination indicator,
  Collatz `⟺` bounded birth energy, conditional on the rigidity
  lower bound as the single unproved hypothesis.

NOT certified: the rigidity lower bound itself (hypothesis only),
and (E) (equivalent to Collatz given rigidity — see §1).

Local validation: `research/m13-replay.py` (exact replay, see §4).
Lean: standalone `lean` with `LEAN_PATH` pointed at the prebuilt
`v4.35.0-rc2` packages (same revs as this repo's `lake-manifest.json`):
`LEAN_PATH=$(for p in <erdos-514>/.lake/packages/*/.lake/build/lib/lean; do echo -n "$p:"; done) lean Collatz/DefectRigidity.lean`.
CI (`lake build` + axiom audit) runs on the PR.

## 3. The attack — and the exact obstruction

Attempt: derive (E) from the two laws every invariant label
satisfies (DEFECT-GEOMETRY §2):

- (L1, binary) `d(n) = d(2n) + d(2n+1)` (as `F₂` sum; the integer
  lift is the local identity of §2(a)).
- (L2, ternary) `d(2n) = Σ_{i=n}^{3n+1} d(i)` (as `F₂` sum).

Step 1 — subdivision. (L1) lifts to the exact conservation
`V_{k+1} = V_k + 2·Z_k` with `Z_k ≥ 0` (certified). There is no
loss term: variation is created by births and never destroyed.

Step 2 — transport bound on births. A birth at `n` means
`p(n) ≠ p(3n+2)`. Joining `n` to `3n+2` by consecutive integers,
each birth forces a defect on the path, so

    Z_k ≤ V_k + V_{k+1} + V_{k+2}        (T)

(the ternary image of level `k` spans levels `k+1`, `k+2`).
Substituting conservation, the right side contains `2·Z_k +
2·Z_{k+1}`: the bound is vacuous as a decay estimate. It says
births are bounded by variation that the births themselves create.

Step 3 — the direction is wrong. Births at level `k` are driven
by label values at levels `k+1`, `k+2` (the ternary image), not by
variation at level `k` or coarser. The replay (§4) exhibits
`Z_6 = 6` with `V_6 = 0`: six births on a level with no variation
at all. No inequality of the form `Z_k ≤ θ·V_k`, or `Z_k` bounded
by any function of `V_j` for `j ≤ k`, can hold for invariant
labels. The loop is self-sustaining: births consume finer-level
variation and produce coarser-level variation.

Step 4 — the ternary law is parity-only with inflating weights.
The integer lift of (L2) is `d(2n) ≤ Σ_{i=n}^{3n+1} d(i)`, but
summing over `n` in a level counts each defect `d(i)` with
multiplicity up to `2^k` (every `n` in the level covers
`i = 2^{k+1} − 1`; replay §4: max multiplicity exactly `2^k` at
`k = 3, 6, 9`). The transport term inflates exponentially in `k`
— the opposite of a contraction. (L2) controls the parity of the
defect count on `[n, 3n+1]`, not its magnitude.

**Obstruction (exact).**

- (O1 — no dissipation) Conservation is exact with `Z_k ≥ 0`.
  The binary law has no sink; any energy inequality needs one,
  and the law cannot supply it.
- (O2 — parity only, inflating weights) The ternary law is an
  `F₂` identity; its integer lift carries weights up to `2^k`.
  It bounds neither the magnitude of `Z_k` nor any contraction
  factor.
- (O3 — circularity / equivalence) The only available upper bound
  on births in terms of variation is (T), which is circular by
  construction (its right side contains the births' own children).
  Combined with rigidity — nonconstant labels are *forced* to have
  linear variation — the bound (E) for the termination indicator
  is *equivalent* to Collatz (certified conditionally). Hence no
  derivation of (E) from (L1)+(L2) alone can exist: (L1)+(L2) are
  exactly the invariance laws (DEFECT-GEOMETRY §2 proves the
  bijection between defect fields and invariant labels), and any
  proof of (E) from them alone would prove Collatz from the field
  laws alone. The missing ingredient must distinguish the
  termination indicator from an arbitrary invariant label, i.e.
  must use genuine orbit dynamics (a uniform meeting/coalescence
  statement), which is the open Collatz content itself.

Relatedly, the affine gate identity
`Q(k) = E(z) + E(C(z)) + L_30(A²(z))` (DEFECT-GEOMETRY §3)
redistributes translation defects but does not bound them: the
residual `L_30` term is itself a translation defect of the same
kind as births (`β(n) = 1` iff the translation defect
`L_{2n+2}(n) = p(n) ⊕ p(3n+2)` is `1`). No rank or gate argument
in the current toolkit turns a translation defect into a bounded
quantity.

**Consequence for the attack queue.** The subdivision/transport
route to (E) is closed: the obstruction is structural, not a
missing computation. The next attack must import a genuinely
dynamical input — e.g. a uniform bound on the extra odd steps
needed for coalescence on a live residual class (cf. the
odd-budget method), or a meeting statement that the defect laws do
not see. Until such an input exists, (E) stays open and equivalent
to Collatz given rigidity.

## 4. Replay (exact, Python 3 stdlib only)

`research/m13-replay.py` (output in `research/m13-replay.out`):

- Part 1 re-runs the PR #26 §6 replay verbatim:
  `inverse steps 4332`, `birth patterns 256` — reproduced exactly.
- Part 2 builds 60 random finite labels on `[1, 2^9)` consistent
  with `p(2n) = p(n)` and `p(2n+1) = p(3n+2)` (union-find over
  the two laws) and checks: conservation `V_{k+1} = V_k + 2Z_k`
  at every level — 0 violations; transport bound (T) —
  0 violations; max `Z_k / max(1, V_k) = 6/1` (trial 16, level 6:
  `Z = 6`, `V = 0`) — births with zero pre-existing variation,
  i.e. (T) is vacuous as a decay mechanism and no `Z_k ≤ θ·V_k`
  bound exists.
- Part 3 measures the ternary-law multiplicity: max multiplicity
  of a defect in `Σ_{i=n}^{3n+1} d(i)` over a level is exactly
  `2^k` (`8`, `64`, `512` at `k = 3, 6, 9`) — the integer lift of
  (L2) inflates weights exponentially (O2).

Run: `python3 research/m13-replay.py`.

## 5. Files

- `Collatz/DefectRigidity.lean` — Lean certification (§2).
- `Collatz.lean` — import added.
- `.github/workflows/verify.yml` — axiom-audit entries for the five
  theorems in §2.
- `research/BACKWARD-M13-ENERGY.md` — this note (spec + attack +
  obstruction).
- `research/m13-replay.py`, `research/m13-replay.out` — exact replay.
