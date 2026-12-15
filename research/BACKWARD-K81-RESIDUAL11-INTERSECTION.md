# Backward K81 — Residual11 intersection of every surviving chart

**Verdict: MIXED — the frontier is pervasively reached, and the kill list is exact where it bites.**
Most surviving chart families DO hit live Residual11 parents, so non-intersection
does not rule them out. But four families are ruled out as Residual11 bridges by
exact modular obstruction (PR #41 spray, M10 frontier/detour/control, 28 atlas
charts), and 25 of the 123 Profile214 rows contain no S-parent below 2^31.
The Residual11 filter itself thins nothing in range: on everything evaluated,
Residual11 coincides with S.

Evidence type: **arithmetic replay** (Python, stdlib only). No Lean theorem claimed.
Replay: `python3 scripts/backward_k81_residual11_intersection.py`
(~8 min; verification: `python3 scripts/k81_verify.py`, seconds).
Full per-arm table (compact, 3MB): `research/backward-k81-results-compact.json`
(hit list with first-hit B/k/ray, exhausted + truncated lists, modular-miss lists).
The full 27MB per-arm table is regenerable in ~8 min from the script and is not
committed.

## The pinned predicate

From PR #11 / M6 replay, PrincipiaMathOrg/collatz-low-clocks @ `11eed2df`:

- `Residual11(B) := Residual4(B) ∧ ¬Class11(B)`, for Profile214 parents `B = 10+144k`.
- `Residual4(B) := test4((B-10)/144) = false`.
- `Class11(B) := k ≡ 12374 (mod 19683)`.
- `test4` replay = M6's `test4_replay` (forwardCheck / bank / shortAncestor /
  pairSearch); `S(B)` via `sparse_iff` over the 18,822 decoded request rays
  (SHA-256 `43684ded…a1e5` verified). Calibration reproduced exactly:
  269 live / 47 paid / 222 survivors on the 13 adjacent progressions.

**What "hits" means.** A chart `C = (x0,dx,y0,dy)` HITS Residual11 iff some value
in its x-domain or y-domain is a live Residual11 parent: `B = 10+144k`,
`B ∈ S`, `Residual11(B)`. A hit means the chart's domain reaches the frontier;
it does **not** by itself discharge `Q(B)` — the smaller equivalent still needs
a rank payment (companion in S, or Below), which is M1/M6 territory, not this job.
For PR #36 rows the hit is stronger: a direct orbit identity on a live parent
(StepOn-payment caveat per the census still applies).

**Window.** Per arm: exact modular pre-filter first (domain AP meets `10 mod 144`
iff `x0 ≡ 10 mod gcd(dx,144)`); survivors get an exact S-scan of up to 2000 AP
values with `B < 2^31`, then full Residual11 replay ascending, stopping at the
first live hit. `MISS-WINDOW-EXHAUSTED` = scan reached 2^31 (exact: no S-parent
below 2^31 in that class). `MISS-WINDOW-TRUNCATED` = 2000-value cap hit first
(a hit may exist beyond the window). B-range covered is recorded per arm.

## Kill ledger

| # | Exact quantified claim | Counterexample / obstruction | Survives | Evidence |
|---|---|---|---|---|
| K81-1 | 28 of 36 atlas charts have BOTH arms disjoint from `10 mod 144` | Exact modular obstruction: e.g. chart #1's domains never contain a Profile214 parent | 8 charts hit (#0,#2,#5,#8,#14,#16,#23,#24; 9 arms) | Arithmetic replay |
| K81-2 | All 4,201 M10 frontier rows, all 35 detour rows, all 11 control rows: both arms disjoint from `10 mod 144` (8,402 + 70 + 22 arms) | Exact modular obstruction: frontier x-domains sit in classes `≢ 10 mod 144` (e.g. `≡ 15 mod 144`); y-arms miss mod 16 | Strip charts (fwd/inv) hit pervasively; payment is the open gate | Arithmetic replay |
| K81-3 | All 41 PR #41 spray rows, both arms (82 arms), disjoint from `10 mod 144` — including the branch-4 chart (48614395, 76527504, 42631167, 67108864, 4, 26): x-domain `≡ 139 mod 144`, y-domain `≡ 15 mod 16` | Exact modular obstruction | Nothing in the spray reaches the frontier; the detour route needs a different (u, k) family, not a longer tail on these | Arithmetic replay |
| K81-4 | 25 of 123 Profile214 rows contain NO S-parent below 2^31 (4 at d=15, 21 at d=16) | Exhaustive scan of each row's class to 2^31 (227–456 values each): zero S-hits | 98 rows hit a live Residual11 parent below 2^31 (first-hit B from 2,119,546 to 2,100,011,770) | Arithmetic replay |
| K81-5 | M1's arms 56+81j and 4526+6561j never are Residual11 parents | Exact modular miss (46 ≢ 0 mod 9; 4516 ≢ 0 mod 9) | The parent family b(j) hits at 26 j's in j<2000, smallest j=72, B=334,954 (ray #4, t=8, source 132,327) — but only 5 of the 26 lie in the 13 certified adjacent progressions (j=640,741,873,984,1014); j=72 is outside the certified cylinders | Arithmetic replay |
| K81-6 | Residual11 thins nothing in range: test4=False and Class11=False on all 2,477 distinct S-parents evaluated, plus 300 random B and 117 large S-parents (B up to 761,194) | No counterexample found; note test4=True was never observed anywhere below 2^31, so its discriminating power there is unproven — the vacuity is measured, not proved | Residual11 = S on everything evaluated below 2^31; the intersection verdicts are driven by S-membership + the modular filter | Arithmetic replay |

## Hit lists (smallest live Residual11 parent per hitting arm)

**Atlas (9 arms, 8 charts)** — full identities in the results JSON:

| chart | arm | identity (x0,dx,y0,dy,a,b) | smallest hit B | ray |
|---|---|---|---|---|
| #0 | x, y | (0,2,0,1,1,0) | 154 (k=1) | #0, t=0, src 615 |
| #2 | y | (1,4,1,3,2,0) | 154 (k=1) | #0, t=0, src 615 |
| #5 | y | (11,32,10,27,5,0) | 442 (k=3) | #0, t=2, src 1767 |
| #8 | x | (10,81,7,64,0,6) | 1306 (k=9) | #0, t=8, src 5223 |
| #14 | y | (123,256,118,243,8,0) | 3034 (k=21) | #0, t=20, src 12135 |
| #16 | y | (199,256,190,243,8,0) | 12826 (k=89) | #0, t=88, src 51303 |
| #23 | x | (433,729,303,512,0,9) | 12826 (k=89) | #0, t=88, src 51303 |
| #24 | x | (604,729,423,512,0,9) | 10810 (k=75) | #0, t=74, src 43239 |

Notes: #0's hit is trivial (halving covers every even parent; payment still
required — `B/2 ∉ S`). #23 is the Mersenne contraction chart. #24 is its
companion class. The other 28 charts are dead as frontier bridges (K81-1).

**PR #36 (98/123 rows hit).** First-hit B per row in the results JSON (min
2,119,546, max 2,100,011,770, all ≥ 196,609 — i.e. above the vacuous paid-label
threshold, so test4=False there is computed, not automatic). The 25 exhausted
rows: bridges #18, #25, #30, #33 (d=15) and #53, #54, #56, #57, #62, #71, #72,
#76, #81, #82, #84, #85, #87, #89, #91, #109, #112, #113, #116, #117, #122
(d=16) — no S-parent below 2^31; dead as Residual11 bridges below 2^31,
unknown above.

**M10 strip charts.** fwd 11,540 / 108,514 arms hit; inv 406 / 10,438 hit;
mix-min 3 / 100 arms hit (`EE|E` y, `EO|O` x, `E|O` x — all at B=154).
87 fwd arms are `MISS-WINDOW-TRUNCATED` (unresolved, may hit beyond the window).
The 209,908 mixed charts were NOT individually intersected — the TSV lists only
their 50 minimal-domain representatives (`mix-min`), intersected here. All other
M10 families are exact modular misses (K81-2).

**M1.** Arms: exact modular miss. Parent family: 26 S-hits in global j<2000,
all Residual11, smallest j=72 (B=334,954); only 5 in the certified 13
progressions (K81-5). The 269 live cases from the pin doc are the t<2000
per-progression window, a different window — no contradiction.

## Totals (127,826 arms)

- `MISS-MODULAR` (exact): 115,657 arms.
- `HIT`: 12,057 arms (atlas 9, M10 11,949, M1 1, PR36 98).
- `MISS-WINDOW-EXHAUSTED` (exact below 2^31): 25 arms (all PR36).
- `MISS-WINDOW-TRUNCATED` (unresolved): 87 arms (all M10 fwd).
- 4,264,140 total S-hits scanned; 2,477 distinct B values Residual11-replayed;
  lazy-bank optimization validated against `m6.test4_replay` on all 2,477.
- All 12,057 recorded ray witnesses recomputed independently from the decoded
  rows (ray hits B, source survives): 0 bad.

## What this kills, what it doesn't

- **Killed as Residual11 bridges:** PR #41's whole spray; M10's frontier,
  detour, and control families; 28 atlas charts; 25 Profile214 rows (below 2^31).
  No chart in these families can ever be the one that covers a live Residual11
  parent — the obstruction is modular, hence depth-independent.
- **Not killed:** the strip charts and the 98 hitting Profile214 rows reach the
  frontier pervasively. Intersection was never going to discriminate them; the
  open gate is rank payment (does the chart's smaller equivalent land in S /
  Below?), which is M1/M6's lane. A chart that hits Residual11 but never pays
  is a bridge to nowhere — that test is not this job's.
- **Not tested:** the 106 bridges (file location unknown; queued separately —
  parent to send); the 209,908 mixed charts individually (only 50 minimal domains);
  anything above 2^31; the 87 truncated fwd arms beyond their windows.

## Sources and provenance

- Predicate + test4/S ports: M6 replay
  (`~/workspace/collatz/backward-m6/scripts/backward_m6_residual_closure.py`),
  PR #11; rays decoded from
  `~/workspace/collatz/backward-m10/TriplingMersenneSupport.lean`
  (PrincipiaMathOrg/collatz-low-clocks @ `11eed2df`, digest verified).
- Atlas: `~/workspace/erdos-cook/backward-sweep/atlas-depth10/charts.json` (36).
- PR #41 spray: rerun of `replay.py` at head `ac09c85` (task cited `0b9accb`;
  head moved; the spray is deterministic, 41 leaves re-derived, branch-4
  certificate present). PR #41 open, not merged; nothing merged here.
- M10: `research/backward-m10/backward-m10-charts.tsv` (63,773 rows) at PR #43
  head `1e1621e`; summary counts (209,908 mixed etc.) from
  `backward-m10-summary.json`.
- PR #36: `CollatzBridges.lean` at head `16d9642`, vendored as
  `research/CollatzBridges-16d9642.lean` for parsing (123 `row` theorems).
- PR #41 head note: this job does not merge PR #41; no merges attempted anywhere.
