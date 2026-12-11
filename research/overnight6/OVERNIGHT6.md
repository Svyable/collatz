# Overnight front 6: gate-free pair certified + Lemma D completed (written) + arm-2 S-gate

Date: 2026-12-11. Author: Muse (subagent, overnight front 6, for Sven).

## Verdict

1. **Gate-free pair Lean-certified.** Both gate-free parents
   `81044074` (j = 17587) and `112396906` (j = 24391) now have
   Lean-checked discharges `Q P B` via `stepon_of_gatefree`, exit 0,
   standard axioms, zero sorry (`G17587.lean`, `G24391.lean`).
   With the 33 paid discharges from `trace-j2800`, **35 of the 49**
   `DischargedFin` cases are Lean-checked; the remaining 14 paid
   cases are still behind the `test4` kernel-`decide` OOM wall
   (sweep bounds 3648–9869), computational-only.
2. **Lemma D completed in writing.** `S` has density zero — in fact
   `|S ∩ [0, X]| = O(X^0.98)` — hence `S` is not `M`-periodic for
   any `M` and contains no infinite arithmetic progression. Gaps
   G1–G3 of the earlier sketch are closed below; G3 dissolves
   (injectivity of residues in a block replaces equidistribution).
   The scalar core (G2 formula + odd-count forcing + survival
   connection) is Lean-checked (`LemmaDCore.lean`, exit 0, standard
   axioms). The parity bijection, binomial tail, and block sum are
   written proofs, not formalized — labeled as such.
3. **Arm-2 S-gate lands.** A uniform arm-2 word
   `OHHPDDDDDPDPPDP` transports arm 2 to `9B − 1` on the subclass
   `j ≡ 7 (mod 8)` (Lean-checked, `Arm2.lean`); at `j = 24391`
   both arms reach the paid pair `B / 9B − 1` with `B ∈ S` —
   matching label, gate cost strictly below parent rank. At
   `j = 17587` (≡ 3 mod 8, outside the subclass) arm 2 reaches a
   different S-gate `c₂ = 48681370 ∈ S` by a 26-move word
   (Lean-checked, including `S(c₂)`), also strictly below parent
   rank with old-model budget above it. Exact obstruction
   constraint: no move-graph path of length ≤ 68 with values
   ≤ 10^14 joins arm 2 at `j = 17587` to `{81044074, 9·81044074 − 1}`
   (meet-in-middle BFS, computational) — matching label there is a
   search target, not an obstruction theorem.

Caveats that travel: standalone mirror setting (`PaidGlue`/`PaidMach`
vendored, no build against upstream imports); `S` is the vendored
18,822-ray table; `Residual11` follows the StrictResidual11 pattern
(`test4 B` vs upstream `test4 (B/144)` is a landing-time check).
Lean-checked vs computational vs written is labeled throughout.

---

## 1. Gate-free pair (Lean-checked)

`B(j) = 10 + 144·(22 + 32j) = 3178 + 4608j`. Both instances:

| j | B | Covered | S(B) witness | sweep B/196609 | Class11 k%19683 | status |
|---|---|---|---|---|---|---|
| 17587 | 81,044,074 | 17587 % 2048 = 1203 | ray 4413, t=0, source 500271 | 412 | 11682 | Lean exit 0 |
| 24391 | 112,396,906 | 24391 % 8192 = 8007 | ray 4447, t=0, source 693807 | 571 | 12897 | Lean exit 0 |

Per file: `ray<idx>_mem` (index lookup), `inS_B_g*` (ray witness),
`residual11_g*` (`test4 = false` by kernel `decide`, sweep bounds
412/571 well inside the certified range ≤ 2819; Class11 false),
`q_gatefree_g*` (`Q P B` via `stepon_of_gatefree`; `Below` is
membership-shape only, unused by the proof), `discharged_fin_g*`
(gate-free side of `DischargedFin`). Axioms: `inS`/`discharged_fin`
`[propext, Quot.sound]`, `residual11` none, `q_gatefree`
`[propext, Classical.choice, Quot.sound]`. Build logs:
`G17587-build.log`, `G24391-build.log` (Lean 4.35.0-rc2,
`-DwarningAsError=true`, importing compiled `PaidMach.olean`).

**T1 status:** `StepOn S DischargedFin` needs all 49 cases + finite
case split. 35/49 Lean-checked (33 paid + 2 gate-free). The 14
blocked paid j's (155664 … 421105) remain the exact residual;
their certificates are computational-only (`trace-j2800/witnesses.json`).

## 2. Lemma D — density zero (written proof complete; core Lean-checked)

**Statement.** `|S ∩ [0, X]| = O(X^0.98) = o(X)`. Hence `S` is not
`M`-periodic for any `M` (nonempty periodic ⇒ density ≥ 1/M; `S ≠ ∅`,
e.g. `154 ∈ S` via ray 0, t=0 — computational), and `S` contains no
infinite arithmetic progression. This closes the all-`M` half of
Nashida E3 and makes the template-replacement cut's "S contains no
AP" input unconditional modulo the characterization below.

**Characterization used.** `c ∈ S` iff some ray `(n, s, b, d)` in the
18,822-ray table and `t ≥ 0` have `c = b + d·t` and
`survives(n + s·t)`, where `survives(x)` means no shortcut iterate
`T^j(x)`, `0 ≤ j ≤ J := bit_length(x) = Nat.log2 x + 1`, lies in
`(0, x)`. This is definitional for the vendored mirror `S`
(`inS`/`rayHits` in `PaidMach.lean`); identification with upstream
`sparse` carries the usual landing caveat. Table facts used
(computational, decoded table): `s ≥ 576 > 0`, `d ≥ 144 > 0`,
`a := v₂(s) ≤ 17` for every ray. (Per-ray the proof needs only
`s, d > 0`; `a ≤ 17` only makes the threshold uniform.)

Fix a ray. It suffices to bound surviving `t` with `b + d·t ≤ X`;
then `x_t := n + s·t ≤ n + sX/d =: Y`. Group by `J = bit_length(x_t)`,
so `x_t ∈ [2^{J−1}, 2^J)`.

**Step 1 (G2 + forcing; Lean-checked in `LemmaDCore.lean`).**
Write `o_J` for the number of odd terms among `x, Tx, …, T^{J−1}x`.
Then `2^J · T^J(x) = 3^{o_J}·x + e` with `0 ≤ e < 3^{o_J}·2^J`
(induction: even step `e ↦ 2e`, odd step `e ↦ 3^{o} + 2e`;
`LemmaD.formula`). Survival gives `T^J(x) ≥ x` (positivity +
no-drop at `j = J`; `LemmaD.survives_forcing`), and `2^J ≤ 2x`, so
`2^J < 3^{o_J+1}` (`LemmaD.forcing`: else `3·3^{o_J} ≤ 2^J` forces
`3·2^J·x ≤ 3·3^{o_J}·x + 3e < 2^J·x + 2^J·2^J ≤ 3·2^J·x`,
contradiction). Hence `o_J > αJ − 1`, `α = log 2 / log 3 ≈ 0.63093`
(`α > 0.6309` since `2^10000 > 3^6309`, exact integer check).

**Step 2 (G1: parity bijection + frozen prefix; written).**
For `J ≥ 1`, the parity-vector map `φ_J : ℤ/2^J → {0,1}^J`,
`φ_J(x) = (x mod 2, φ_{J−1}(Tx mod 2^{J−1}))`, is a bijection.
(`Tx mod 2^{J−1}` depends only on `x mod 2^J`: shifting `x` by `2^J`
shifts `Tx` by `2^{J−1}` or `3·2^{J−1}`. Inverse: given `(ε, v)`,
let `y` be the unique class mod `2^{J−1}` with `φ_{J−1}(y) = v`;
if `ε = 0`, `x = 2y`; if `ε = 1`, solve `3x + 1 ≡ 2y (mod 2^J)` —
3 is invertible mod `2^J` and the solution is odd. Uniqueness is
immediate from `Tx ≡ y` and the parity.) Moreover the first `m`
parities of `x` depend only on `x mod 2^m`: if `x ≡ y (mod 2^{m+1})`
then `x, y` have the same parity and `Tx ≡ Ty (mod 2^m)`
(`Tx − Ty` is `(x−y)/2` or `3(x−y)/2`), so induction applies.
Along the ray, `x_t ≡ n (mod 2^a)` since `2^a ∣ s`; hence the first
`a` parities are frozen, and `φ_J` restricts to a bijection from the
coset `{x mod 2^J : x ≡ n (mod 2^a)}` (size `2^{J−a}`) onto parity
vectors with that frozen prefix (same size; injectivity suffices).

**Step 3 (G3 dissolved: injectivity, no equidistribution; written).**
In one block (`J` fixed), distinct `t` give distinct residues
`x_t mod 2^J`: both lie in `[2^{J−1}, 2^J)`, so congruence mod `2^J`
forces equality, and `s > 0` forces `t = t'`. Therefore the number
of surviving `t` in the block is at most the number of residue
classes in the coset whose parity vector satisfies Step 1's
condition. The frozen prefix contributes `f ≤ a` ones, so the free
`L := J − a` parities contain `> αJ − 1 − a` ones. For `J ≥ 253`
and `a ≤ 17` this is `≥ 3L/5` (since `(α − 3/5)·253 > 0.0309·253
= 7.82 ≥ 1 + 0.4·17 = 7.8`). By the binomial tail bound
`Σ_{k ≥ 3L/5} C(L,k) ≤ (3/2)^{−3L/5} (5/2)^L`
(each term `C(L,k)(3/2)^k ≤ Σ_k C(L,k)(3/2)^k = (5/2)^L`),
the block count is `≤ exp(0.67301·L) = 2^{0.97096·L} ≤ 2^{0.98J}`.

**Step 4 (block sum; written).** Blocks with `J < 253` contribute
`O(1)` per ray (`x_t < 2^253`). Blocks `J ≥ 253` with `x_t ≤ Y`
contribute `Σ_{J ≤ log₂Y+1} 2^{0.98J} = O(Y^{0.98}) = O(X^{0.98})`
per ray (constants depend on the ray). Finite union over 18,822
rays: `|S ∩ [0, X]| = O(X^{0.98})`. ∎

**Labels.** Steps 2–4 are a complete written proof, not formalized.
Step 1 is Lean-checked (`LemmaDCore.lean`: `formula`, `forcing`,
`survives_forcing`; axioms `[propext, Quot.sound]`, resp.
`[propext, Classical.choice, Quot.sound]` for `survives_forcing`).
Remaining formalization target, exact: `φ_J` bijection + frozen
prefix + binomial tail + block sum in Lean. No mathematical gap
remains; the earlier G1–G3 are closed as mathematics.

## 3. Arm-2 S-gate (Lean-checked + computational obstruction)

Moves `D` (double), `H` (halve), `O` (odd step), `P`
(`(2x−1)/3`, `x ≡ 2 mod 3`) preserve any invariant label `P`
(`labelD/H/O/P` in `Arm2.lean`, axioms `[propext, Quot.sound]`).

**Uniform words (Lean).**
- Arm 1, all `j`: `DDPDDDDPD : 56 + 81j ↦ 3178 + 4608j = B(j)`
  (`arm1_word`).
- Arm 2, `j = 8k + 7`: `OHHPDDDDDPDPPDP : 4526 + 6561j ↦
  28601 + 41472j = 9B(j) − 1` (`arm2_word`). Validity of this word
  as a function of `j` is exactly `j ≡ 7 (mod 8)` (computational,
  `arm2_verify.py`: 32/256, 128/1024, … residues, all `≡ 7 mod 8`).

**Matching label at j = 24391 (Lean).** `24391 = 8·3048 + 7`, so
arm 1 reaches `B = 112396906`, arm 2 reaches `9B − 1`, and
`B ∈ S` (Section 1). Gate cost `B < 8192·758679115` (parent rank,
strict; ratio `1.8×10⁻⁵`), old-model budget `1769481·B` above
parent rank (factor 32.0). `arm2_matching_24391`, standard axioms.
This is the arm-2 edge the template-replacement report named as
the next legal move, at this instance/subclass: both arms reach
the same paid pair below parent rank. Scope: one subclass
(`j ≡ 7 mod 8` for the word; `B ∈ S` is per-instance), not a
uniform crossing rule, not neighbourhood cover.

**Arm-2 gate at j = 17587 (Lean).** `17587 ≡ 3 (mod 8)`: the
uniform word is invalid. Bounded BFS over the move graph
(depth ≤ 26, `arm2_bfs.py`, computational) found the 26-move word
`OHOHOHHHHOHOHHHODDPDDPDDPD` sending arm 2 `115392833` to
`c₂ = 48681370`, with `c₂ ∈ S` via ray 0, `t = 338064`, source
`194725479` — all Lean-checked in `arm2_gate_17587` including
`inS 48681370 = true`. Cost `c₂ < 8192·547047499` strict
(ratio `1.1×10⁻⁵`), old budget `1769481·c₂` above parent rank
(factor 19.2). So arm 2 crosses the old cut at this instance too,
but at a different label than arm 1's `81044074`.

**Obstruction constraint (computational).** Meet-in-middle BFS
(`arm2_mitm.py`): from arm 2 at `j = 17587` (164,193 values within
34 moves, cap 10^14) and from `{81044074, 9·81044074 − 1}`
(221,755 values within 34 moves), intersection empty. Hence no
matching-label path of length ≤ 68 with values ≤ 10^14. Per the
cut distinction this is a search target / constraint for the next
attempt (any matching word is longer or leaves the cap), not an
obstruction theorem — no preserved predicate is claimed. Next
sharp step: arm-2 words for the other residue classes mod 8
(slope forced `512/81` for an identity `A2 ↦ 9B − 1`), or a
matching path beyond the cap.

## 4. Files and verification

In `research/overnight6/` (this PR): `OVERNIGHT6.md` (this report),
`G17587.lean`, `G24391.lean`, `Arm2.lean` (import `PaidMach`),
`LemmaDCore.lean` (core-only), `PaidGlue.lean` + `PaidMach.lean`
(vendored machinery copies from `trace-j2800`, so the packet is
self-contained), `arm2_verify.py` + `arm2_mitm.py` (stdlib,
standalone), `verify.sh`. CI workflow
`.github/workflows/overnight6.yml` compiles
`PaidGlue → PaidMach → {G17587, G24391, Arm2}` and `LemmaDCore`
with `-DwarningAsError=true` and checks axiom audits contain no
`sorryAx`. Local build record: all five files exit 0,
Lean 4.35.0-rc2, standard axioms only, zero sorry/admit/native_decide.

**Residual, exact:** (i) 14 paid `test4` decides (memory wall,
bigger machine or restructured decide); then T1 finite assembly.
(ii) Lemma D Steps 2–4 formalization (mathematics closed).
(iii) Arm-2 matching label at `j ≡ 3 (mod 8)` instances / other
residue classes; uniform crossing rule still open. (iv) Landing
checks (`test4 B` vs `test4 (B/144)`, upstream `S` identification).
