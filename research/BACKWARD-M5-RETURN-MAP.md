# Backward Method 5 — return-map inversion on the (2;1,4) section

Date: 2026-12-10. Author: Muse (subagent, backward method 5, for Sven).
Branch: `research/backward-m5-return-map`. Status: **OPEN — no
coalescence-failure class exhibited; bounded evidence only, no theorem.**
Label: **computational evidence** (not a certified reduction).
Lean slice: definitions + `decide` instances only, validated exit 0 with
`lean` alone (see below). No Palomar submission, no upstream PR.

## Verdict (first)

**OPEN.** The return map on the (2;1,4) section has **no infinite
unpaid chain in range, and no coalescence-failure class was exhibited**.
Every forward return-orbit descends below its start within ≤ 4 returns;
every climbing return is paid by a subsequent return; the profile pairing
`b ~ 9b−1` meets 20,000/20,000 times. The only infinite chains exhibited
are **paid** (backward chains, growth > 1 per link) or **not positively
realizable** (formally consistent parity paths whose 2-adic fixed points
are 0, negative, or non-integer rationals). This does **not** prove the
universal coalescence rule — a proof that the return map has no infinite
obstruction would be (part of) that rule, and it is not achieved here.
Bounded evidence toward it only.

## 1. Definitions (spec first)

`T` is the shortcut map (`Collatz.Engine.collatzStep`):
`T(n) = n/2` if `n` even, `(3n+1)/2` if `n` odd.

**Section.** `S = {10 + 144k : k ≥ 0}` — the (2;1,4) family
(`g=2, d=1, D=4`; `collatz_iff_profile214` in
`Collatz/PrincipiaAdjacent.lean`: `P(10+144k) ↔ P(89+1296k)`).

**Return map.** For `n ∈ S`, `ρ(n)` = least `j ≥ 1` with `T^j(n) ∈ S`,
`R(n) = T^ρ(n)(n)`. **`R` is PARTIAL.** An orbit may reach 1 without
re-entering `S` — e.g. `10 → 5 → 8 → 4 → 2 → 1`, so `R(10)` is
undefined and 10 terminates outright. In range, 4.42% of section points
terminate without return (see §2). A return with `R(n) < n` is
**descending**; `R(n) > n` is **climbing**.

**Excursion word and affine form.** The excursion from `n` to `R(n)` has
a parity word `w` (`0` = even step, `1` = odd step), `a` = #odd steps,
`b = ρ(n)`. Then exactly

    R(n) = (3^a · n + c) / 2^b

for an explicit `c` computed from `w`. The replay asserts this identity
on every returned point (95,580/95,580). Climbing is therefore an exact
condition on the word: `R(n) > n ⟺ 3^a·n + c > 2^b·n`.

**Coalescence reading (Dec 10 reframe).** `R(n) < n` is a downhill move
between orbits: `n` meets the smaller orbit of `R(n)` at `R(n)` itself.
A climbing return gives no downhill witness at S-level, but the meeting
point may be larger than both starts, so a climbing return is tested for
a **climb witness**: some `m ∈ S`, `m < n`, whose orbit meets the orbit
of `n` at a point `p ≥ n` (depth-bounded on both sides). A point with a
climbing return and no climb witness is **unpaid at the section**
(`UnpaidAtSection` in the Lean slice); an infinite class of such points
is the **coalescence-failure class** — the return-map obstruction, i.e.
a class with no coalescence witness, an orbit that never meets a smaller
orbit (at S-level). Forward unpaid chains and backward unpaid chains are
defined in the Lean slice (`UnpaidBackwardChain`); a nonincreasing
sequence of naturals stabilizes, so an injective unpaid backward chain
would be an `R`-fixed point — a Collatz cycle through `S` (stated as a
PIN, proof pending; per the zeta critique, no effort is spent on
cycle-counting beyond this observation).

**Inversion.** `R⁻¹(y)` = `{x ∈ S : R(x) = y}`, computed by backward
search in the `T`-tree. Preimages of `v` are `2v` (always) and
`(2v−1)/3` if `v ≡ 2 mod 3` (shortcut map — **not** `(v−1)/3`, the
full-map formula; the smoke test caught this, and the corrected
relation is verified: `R(x) = y` for every enumerated preimage).
Structural fact: `S`-points are `≡ 1 mod 3`, so the first backward step
from `y ∈ S` is forced doubling (`2y`); odd preimages appear only at
nodes `≡ 2 mod 3`.

## 2. Replay: returns to the section (k < 100,000; step cap 100,000)

Command: `python3 scripts/return_map_m5.py research/return_map_m5_results.json`
(10.4 s, stdlib only, deterministic). Raw output: `research/return_map_m5_results.json`.

| quantity | value |
|---|---|
| section points tested (k < 100,000; n < 14,400,010) | 100,000 |
| returns (R defined) | 95,580 (95.58%) |
| terminate without return (orbit reaches 1 first) | 4,420 (4.42%) |
| no return and no 1 within 100,000 steps | 0 |
| return time ρ: min / mean / max | 5 / 68.903 / 293 |
| ρ = 5 count (most common; exactly 5⁵ — a structured 5-step family, not pursued) | 3,125 |
| descending returns | 95,203 |
| climbing returns | 377 (0.394% of returns) |
| fixed returns (R(n) = n) | 0 |
| max climb ratio R(n)/n | 205.463 at n = 907,066 (R = 186,368,554) |
| min return ratio | 6.9e-07 |
| returns landing on 10 | 54,117 (56.6% of returns) |
| distinct return values | 7,144 |
| section points in the image of R | 7.039% |
| preimages of 10 in range | 54,117 (max); mean preimage count 13.379 |

**Exact climbing characterization.** All 377 climbing returns have
`3^a > 2^b` (unbounded type: no finite threshold `c/(2^b − 3^a)`
applies). Climbing ⟺ the excursion word has `a/b > log 2 / log 3 ≈
0.631` — a long opening climb. Top type: `(3^a, 2^b) = (3¹⁴, 2²²)`,
13 cases. There is no bounded-threshold climbing type in range:
climbing is not a small-`n` phenomenon, it is a word-shape phenomenon.

## 3. Forward chains: no unpaid chain in range (k < 20,000, ≤ 60 R-steps)

Iterate `R` from each section point until the orbit goes below its
start (or `R` is undefined = terminates). **Never-descended: none.**
Iterations to descend: 1 → 19,941; 2 → 51; 3 → 7; 4 → 1. Terminated
via undefined return: 929. **Max consecutive climbing returns: 1.**
Worst case: n = 65,530, descends at iteration 2. So no forward
`R`-orbit in range is an infinite unpaid chain, and no unpaid run
exceeds length 1.

## 4. Profile pairing: b meets 9b−1, 20,000/20,000 (D = 400 per side)

For `b ∈ S`, `k < 20,000`, the 400-step orbits of `b` and `9b−1`
(`= 89+1296k`) always intersect. Non-meeting: 0. This is the direct
coalescence content of (2;1,4): `Term(b) ⟺ Term(9b−1)` follows from
meeting, and the meeting is universal in range at modest depth.

## 5. Climb witnesses: 40/100 paid above; the other 60 paid by the next return

For climbing returns (`k < 30,000`, depth 300 per side), a climb witness
is a smaller section point `m` whose orbit meets `n`'s orbit at `p ≥ n`.
Seen set: 52,678 points. Witnessed: **40/100**. Unwitnessed: 60, with
`k mod 32` clustering: `7 → 27`, `27 → 8`, `5 → 7`, `23 → 6`, `31 → 5`,
`11 → 3`, `1 → 2`, `3 → 2` (45% at `k ≡ 7 mod 32`, i.e.
`n ≡ 1018 mod 4608`).

Follow-up (`scripts/return_map_m5_followup.py`, log in
`research/return_map_m5_followup.log`): the 60 unwitnessed are **all
paid within ≤ 4 returns** — `R²(n) < n` for 54, one more terminates at
the second return (`n = 3,552,058`, `R²` undefined), and the remaining
5 descend at iteration 3 (4 cases) or 4 (1 case). So the
`k ≡ 7 mod 32` cluster is a **one-step-delay class, not an obstruction
class**: its members lack an above-start S-witness at depth 300, but
their next return descends. It is positively realizable (actual
integers: 65,530, 120,826, 286,714, …) and it is **not** a
coalescence-failure class, because the failure would require no
downhill move at any return depth.

## 6. Inversion: preimages, growing preimages, the greedy chain

**Growing preimages.** For image points `y ∈ S`, `k < 1,000` (985
tested): a growing preimage `x ∈ S`, `x > y`, exists at backward depth
≤ 12 for 934. The 51 missing at depth 12 **all satisfy `9 | k` and
`27 ∤ k`** (image points with `9 | k`: 111 of 985; with `27 | k`: 38,
none missing). At backward depth ≤ 18, **all 51 gain a growing
preimage** (0 still missing). The mod-9 correlation is a depth effect,
not an obstruction: `9 | k` points have deeper preimage trees.

**Greedy backward chain (paid).** From `y = 10`, repeatedly take the
smallest growing preimage (depth ≤ 14, then ≤ 20): **97 links**, every
link paid (`to > from`; growth per link min 1.249 in the first 67,
min 2.809 in the extra 30; mean 197.1 in the first 67). First links:
`10 → 154 → 11,674 → 1,770,922 → 1,208,949,418 → …`, reaching ~10¹¹⁹
at link 67 and continuing. The procedure never stalls at depth ≤ 20.
This is an explicit infinite-chain *procedure* producing paid links
only — an infinite backward chain exists (by iteration, as long as
growing preimages exist), and it is not unpaid.

**S-avoiding branches.** Most backward branches never return to `S`.
The doubling path `10·2^i` never re-enters `S`: residues mod 144 cycle
`16, 32, 64, 128, 112, 80` from `i = 3` (checked `i ≤ 500`), and in
general `10·2^i ≡ 0 mod 8` for `i ≥ 1` while `10 ≡ 2 mod 8`. Its
parity path is `(0,0,0,…)`, whose 2-adic fixed point is `ξ = 0` —
formally consistent, not a positive integer.

## 7. Realizability distinction (standing instruction)

| object | status | evidence |
|---|---|---|
| backward chains (97 links, paid, growth > 1) | positively realizable | explicit integers, `R(to) = from` verified per link |
| climbing returns; `k ≡ 7 mod 32` unwitnessed class | positively realizable | explicit integers (65,530, …); paid within ≤ 4 returns, so not an obstruction class |
| doubling path `10·2^i`, parity `(0,0,0,…)` | formally consistent only (as a return-chain) | 2-adic fixed point `ξ = 0 ∉ ℤ_{>0}`; the integer path exists but never lands in `S`, so it yields no `R`-preimage |
| periodic parity words, `L ≤ 6` (126 words) | formally consistent only, except `(1,0)` | exact ℚ fixed points `ξ = C/(2^L − 3^a)`, `T^L(ξ) = ξ` verified; the only positive-integer fixed points are rotations of `(1,0)` (`ξ = 1, 2`, the 1↔2 cycle). All others: `0, −1, 1/5, 2/5, 4/5, −5, −7, −10, …` |
| an infinite unpaid chain / coalescence-failure class | **not exhibited** | no forward unpaid chain in range; no `UnpaidAtSection` point surviving deeper checks |

The formally consistent objects live in `ℤ₂` (parity paths always
define a 2-adic integer); positive realizability additionally requires
the mod-9 part of `S`-membership, which a parity path does not control.
No formally consistent path manufactures a positively realizable unpaid
chain here.

## 8. External leads surveyed (Dec 10 news check) — both dropped

**Edward Y. Chang** — arXiv:2603.11066 (v6, 22 Apr 2026) and
arXiv:2603.25753, *A Structural Reduction of the Collatz Conjecture to
One-Bit Orbit Mixing*. Odd-to-odd (Syracuse) map, burst–gap
decomposition, a gap-return map acting as an exact bijection on high
bits, Map Balance Theorem, single-bit bottleneck (bit 4 mod 32 at
burst-ending times), Carry Independence Conjecture. The framework is
explicitly conditional ("key hypotheses remain open", "not a complete
proof"). **No usable lemma** for the (2;1,4) section inversion: his
return map is the Syracuse gap-return map, not return to `S =
{10 mod 144}`; nothing transfers without new work. **No falsification.**
Adjacent note only: his obstruction is also orbitwise concentration
(returns concentrating on a sustaining core) — the same shape as a
coalescence-failure class, at a different section.

**Eduardo Santana** — arXiv:2601.03297 (v9, 11 Nov 2026, now
*Thermodynamic Dictionary for Syracuse-like Maps*). Claims finiteness
of cycles; the **"no divergent orbits" proof was removed by the author
in v7** ("removed the flawed proof of the non divergence"). The
recurrence-implies-periodicity lemma (topology with basis `{{n, 2n}}`)
is vacuous for divergent orbits: Poincaré recurrence constrains
recurrent points only, and a divergent orbit is not recurrent.
**No usable lemma; no falsification** of M5, which is about
escape/coalescence, not cycle-counting (zeta critique). Surveyed and
dropped.

## 9. What would falsify this / next steps

- A residue class of climbing returns with no `R^k`-descent for large
  `k` (i.e. a genuine `UnpaidAtSection` class), or a profile-pairing
  non-meeting `b` at larger depth/bound.
- A growing-preimage failure at large backward depth (depth 18 closed
  all `k < 1,000` image points; push the bound/depth).
- The universal coalescence rule itself (proving no infinite
  obstruction for all `n`, not just in range) — the Lean slice pins the
  definitions (`ReturnMap`, `ClimbWitnessAtSection`,
  `UnpaidAtSection`, `NoUnpaidBackwardChain` as a PIN); the proof is
  open. The missing lemma with most leverage is a uniform bound on
  unpaid runs (in range: ≤ 1 consecutive climb, ≤ 4 returns to
  descend) — prove it, and the return-map half of universal
  coalescence follows for this section.

## 10. Artifacts and reproducibility

- `scripts/return_map_m5.py` — main replay (run: `python3
  scripts/return_map_m5.py research/return_map_m5_results.json`).
- `scripts/return_map_m5_followup.py` — R²-payment, depth-18
  preimages, chain continuation (log:
  `research/return_map_m5_followup.log`).
- `research/return_map_m5_results.json` — full replay output.
- `research/ReturnMapM5.lean` — spec-first Lean slice (definitions +
  `decide` instances; `NoUnpaidBackwardChain` is a PIN, unproved).
  Validated: `elan run leanprover/lean4:v4.35.0-rc2 lean
  research/ReturnMapM5.lean` → exit 0, no sorry, no native_decide.
  Not in the lake build closure (`research/` is not built by CI);
  no full lake build was attempted, so no BUILD-LOCK was needed
  (the brief's path `~/workspace/erdos-cook/backward-sweep/BUILD-LOCK`
  does not exist on this VM).
- Method note: the odd-preimage formula for the shortcut map is
  `(2v−1)/3` at `v ≡ 2 mod 3`; the first version used the full-map
  `(v−1)/3` and the smoke test caught it before any result was taken.
