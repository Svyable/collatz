# Backward Method 1 — BlockingSource / request-frontier contingency at all 222 survivors

Date: 2026-12-10. Author: Muse (subagent, for Sven). Status: **CLOSED — 222/222.
The contingency is the uniform unpaid-adjacent mechanism (rank 3), in instance
form.** Computational evidence only — no Lean theorem is claimed.

## Verdict

Every one of the 222 survivors of the sparse-membership-transfer falsification
is recovered by the BlockingSource / request-frontier contingency. The
coalescence-instance rate is **222/222 (100%)**, uniform across all 12
progressions that contain survivors. There are no coalescence-failure classes:
no failing progression, no structural feature shared by failures, because
there are no failures.

This is the universal rule in instance form: for each survivor, the
contingency exhibits a meeting between the survivor's orbit and a smaller
orbit — no smaller *adjacent parent in S* required.

## What was tested

Survivor j: b = 3178+4608j ∈ S ∩ Residual11, b₀ = 298+432j ∉ S (window
t < 2000 on each of the 13 depth-8 progressions; the list in
`research/backward-m1-survivors.tsv` was verified by exact recomputation, not
trusted — see below). Arms, exact for every j (asserted in-script):
T⁵(b) = b₀, T⁴(b₀) = 56+81j =: arm1, T⁴(9b₀−1) = 4526+6561j =: arm2.

For each survivor: let n* be the smallest blocker source for B
(BlockingSource(B, n): n > 1, drops(n, Nat.size n, n) = false, and an actual
request at source n has parent c ≥ B). The paid interval is [1, n*−1]. The
contingency recovers Q(b₀) iff both arms have genuine orbit representatives
r1, r2 in the paid interval. The adjacent identity + the depth-8 meeting then
close Q(b).

Coalescence instance per survivor (the reframe): m1 = r1, meeting point r1 —
b's orbit reaches r1 in 9+s1 steps (b → b₀ in 5, b₀ → arm1 in 4, arm1 → r1
in s1), with r1 < b₀ < b in all 222 cases. Second arm: m2 = r2, meeting point
r2, on (9b₀−1)'s orbit in 4+s2 steps, r2 < b₀ < b in all 222 cases. Adjacent
coalescence: the orbits of 4525+6561j and 4526+6561j meet at w (first meeting
in the second orbit's walk order), in 4–8 steps per side in all 222 cases.

## Validations (all in `scripts/backward_m1_contingency.py`)

- Ray table: decoded from the pinned upstream
  `TriplingMersenneSupport.lean` (PrincipiaMathOrg/collatz-low-clocks commit
  `11eed2df36508618af4ec2a3df933af752e8d6d2`); the decoder SHA-256-checks the
  18,822-ray table (`43684ded…1e5`).
- `survives_fast` == `principia_gate_free.survives` on [1, 5000).
- Residual11 port validated against the Node replay
  (`scripts/principia_residual_gate_witnesses.cjs`) at B = 2,952,298 /
  81,044,074 / 112,396,906 (all fields).
- j=640 blocker arithmetic reproduced exactly: 81,842 candidates, 36,485
  blockers, 21,931 distinct blocker sources, n* = 53,359 (ray 58, t = 0,
  parent 3,035,530); adjacent meeting 1,773,380 in 6 steps on both sides.
- Survivor list recomputed from scratch (|S(b)| = 8,851, |S(b₀)| = 78,141,
  live = 269, paid = 47, survivors = 222): exact set equality with the
  listed 222. The 47 paid cases are untouched by this test.
- Blocker scan is a heap-merge over per-ray candidate sources (first
  surviving source is n*); max 5 pops per survivor, 664 pops total — this is
  what made the four previously-untestable progressions (B ≈ 1.5–4.7×10⁸)
  cheap. Full run: 28.8 s on this VM.

## Results per progression (survivors / recovered)

| progression | recovered | n*/B range | s1 range | s2 range |
|---|---|---|---|---|
| 5+16t | 14/14 | 0.0038–0.0190 | 0–28 | 13–58 |
| 24+32t | 37/37 | 0.0017–0.0179 | 0–4 | 13–92 |
| 9+32t | 2/2 | 0.0025–0.0193 | 0–6 | 79–92 |
| 0+64t | 26/26 | 0.0009–0.0192 | 0–76 | 17–87 |
| 1+64t | 22/22 | 0.0008–0.0187 | 0–50 | 15–105 |
| 112+128t | 39/39 | 0.0004–0.0136 | 1–7 | 17–111 |
| 4+128t | 1/1 | 0.0033 | 17 | 46 |
| 17+128t | 2/2 | 0.0005–0.0012 | 19–21 | 37–38 |
| 16+256t | 23/23 | 0.0002–0.0176 | 0–105 | 34–128 |
| 100+256t | 1/1 | 0.0011 | 44 | 44 |
| 246+256t | 51/51 | 0.0002–0.0183 | 0–76 | 13–154 |
| 241+256t | 4/4 | 0.0003–0.0011 | 24–101 | 33–84 |

Full 222-row table: `research/backward-m1-contingency-results.md`;
machine-readable: `research/backward-m1-contingency-results.tsv`.

## Quantitative patterns

- **n* saturates.** For large B the smallest blocker is a fixed ray source:
  n* = 497,991 in 131 cases, 497,823 in 74 cases; n*/B falls to 0.00021 at
  the largest survivor (B = 2,332,121,194). The paid interval is thinnest in
  relative terms exactly where B is largest, and the arms still land in it.
- **arm1 is often already paid:** s1 = 0 in 18 cases (arm1 itself lies in
  [1, n*−1]); s1 ≤ 105 everywhere. s2 ∈ [13, 154].
- **Meeting point larger than both starts — exercised, not hypothetical:**
  the adjacent meeting point w exceeds both starts (4525+6561j,
  4526+6561j) in 28/222 cases — all of (1,64) 22/22, (17,128) 2/2,
  (241,256) 4/4 — with w/start up to 2.848 (constant 2.848 across
  (241,256), affine structure). No downhill Collatz step is needed: arm2
  itself exceeds b (arm2/B → 6561/4608 ≈ 1.4238), and the move between
  orbits into the paid interval is what is downhill.
- **Strongest form, twice:** at (100,256) j=102756 and (246,256) j=421110,
  both arms reach the *same* paid representative (r1 = r2, in the same step
  count, 44 and 62) — the two arms' orbits meet at a common paid point.
- **Previously untested four close:** (4,128) j=32772, (17,128) j=90001,
  (100,256) j=102756, (241,256) j=97777 — all RECOVERED. The two
  backward-tree survivors (0,64) j=11008 and (112,128) j=132336 also close
  here, so the contingency subsumes the backward-tree route (2/222) entirely.
- **The 8 smallest survivors re-checked:** j=640, 741, 873, 984, 1014, 2433,
  5392, 7920 — all RECOVERED, matching the earlier spot test (including
  j=7920, s1 = 1).

## What this does NOT claim

- Computational evidence, not a Lean theorem. The six-lemma chain is
  conditional: L1/L2/L4/L6 are proved in source, L3 (strong induction from
  no-blockers-through-N) and L5 (Q(b₀) recovery from paid representatives)
  remain open as Lean lemmas. Nothing here is submission-ready; the next
  target is StepOn (AdjacentPaid ∪ GateFree) and the L3/L5 formalization.
- The claim is per-survivor in the t < 2000 window (222 cases), not a
  universal statement over all j. A universal rule would need the
  blocker/arm structure proved as a function of j, not 222 instances.
- No claim about the paid 47, the gate-free witnesses, or Residual11 itself
  beyond the re-verification above.

## Note on the zeta critique (recorded, not re-litigated)

Cycle-counting is not the endgame. The job is ruling out escape, which
coalescence does by meeting smaller orbits — that is what this test measures
(a meeting with a smaller orbit per survivor, via the paid interval), and it
is the frame the results above are reported in. No effort was spent on
cycle-counting.

## Replay

```
curl -sL -o /tmp/TriplingMersenneSupport.lean \
  https://raw.githubusercontent.com/PrincipiaMathOrg/collatz-low-clocks/11eed2df36508618af4ec2a3df933af752e8d6d2/Collatz/Community/Ledger/TriplingMersenneSupport.lean
python3 scripts/backward_m1_contingency.py /tmp/TriplingMersenneSupport.lean
```

The script re-verifies the survivor list, re-runs all 222 contingency tests,
and regenerates the results files; it exits nonzero on any mismatch. CI
(`.github/workflows/backward-m1-contingency.yml`) runs the same replay on the
PR and requires the committed results to match the fresh run byte-for-byte.
No lake build is needed for this check (no Lean files added); the standard
verify workflow runs unchanged.
