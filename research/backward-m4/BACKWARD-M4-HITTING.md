# Backward Method 4 — F-tree hitting census (REFRAMED)

**Verdict: FALSIFIED in the stated class.** The backward F-tree hits a smaller
orbit for only **49.87% of odd n ≤ 100,000** (depth ≤ 8, table 3,000,000).
The F-tree rescues only **1,533 of 26,600** baseline misses and saturates at
depth 3. The failures are the coalescence-failure classes, named exactly
below. This is a computational falsification, not a Lean theorem and not a
disproof of Collatz. No merge is requested by this PR's author; the landing
coordinator owns the merge tap.

## 0. Reframe (Sven, Dec 10, 06:19 CT)

The job changed from a DESCENT statement to a HITTING statement. Smaller-orbit
coalescence is the #1 Collatz method; this burner is its backward-tree
subroutine. Do not search for a decreasing potential function — the forward
measure lane is triply killed, and a backward descent is a secondary question
at best. (The descent search was run under the original brief and is kept as
§6: both the LIN and LOG backward-measure families are falsified.)

The zeta critique, recorded not re-litigated: cycle-counting is not the
endgame; the job is ruling out escape via meetings with smaller orbits.

## 1. The hitting statement, stated first

Pinned objects: `T` is the shortcut Collatz map (`T(n) = n/2` for even `n`,
`(3n+1)/2` for odd `n`); `F` is the iterated-bridge step of gap-sweep cell-1,
total on odd `w`, 4 branches (F1 LemmaA `g ≥ 2`, F2 M2, F3 LemmaA-at-exit,
F4 R2-recurse). `F(w)` is a MEETING ORIGIN: `T^a(w) = T^c(F(w))` for some
`a, c`; hence by induction the T-orbit of `w` meets the T-orbit of `F^j(w)`
for every `j`.

Let `O(m) = {T^k(m) : k ≥ 0}` be the forward T-orbit of `m`, and
`minOrig(x) = min { m ≥ 1 : x ∈ O(m) }`.
For odd `n`, the backward F-tree to depth `D` is
`B^F_D(n) = { w odd : F^j(w) = n for some 0 ≤ j ≤ D }`.

**H(D, N_F, N):** for every odd `n ≤ N`, the set `B^F_D(n) ∩ [1, N_F]`
contains a node `w` with `minOrig(w) < n`.
A witness is `(w, m, j, b)`: `F^j(w) = n`, `T^b(m) = w`, `m < n`. Then `O(m)`
coalesces with `O(n)` through `w` and the F-chain meetings. The meeting point
`w` may EXCEED both `n` and `m`; the downhill move is `m < n`, BETWEEN
orbits, not a downhill Collatz step. That is the relaxation.

**Baseline B(N) (exact, depth-free):** `n` hits iff `minOrig(n) < n`
(`n` itself lies on a smaller T-orbit). Proof of the reduction: the
T-ancestor tree of `n` hits `O(m)`, `m < n`, iff `n ∈ O(m)`. (⇒) `x` in
tree(`n`) ∩ `O(m)` gives `T^a(x) = n`, `T^b(m) = x`, so `T^(a+b)(m) = n`.
(⇐) `n` is in tree(`n`) ∩ `O(m)` at depth 0. Hence for the T-ancestor tree
the depth bound is vacuous. In particular every `n` divisible by 3 misses:
its T-ancestor tree is the pure doubling ray `{n·2^j}` (`n ≡ 0 mod 3` has no
odd preimage, and neither does any `n·2^j`), so `minOrig(n) = n`. Also every
`n ≡ 2 mod 3` hits: its odd predecessor `(2n−1)/3 < n` reaches `n` in one
step. The baseline is the control: H can only rescue baseline misses via
depth ≥ 1 tree nodes.

**Secondary H_orb(D, N_F, N):** `B^F_D(n) ∩ [1, N_F]` contains a node `w < n`
— equivalently, `n` lies on the F-orbit of some odd `m < n` within `D`
F-steps. `H_orb ⇒ H` (take `w = m`).

**Bounds used:** `N = 100,000` (odd `n` tested), `N_F = 3,000,000` (F-table),
`V_MAX = 3,000,000` (`minOrig` computed exactly to this bound), `D = 0..8`.

## 2. Results — the census

### Baseline (all n ≤ 100,000; minOrig exact to 3,000,000)

| | hit rate |
|---|---|
| all n | 0.4686 (46,858/100,000) |

Misses by `n mod 3`: 0: **33,333/33,333** (all); 1: 19,809/33,334; 2: **0/33,333**.
Smallest misses: 1, 3, 6, 7, 9, 12, 15, 16, 18, 19, 21, 24, 25, 27, 28, 30, …

### H — F-tree × T-orbit (odd n ≤ 100,000)

| D | hit rate |
|---|---|
| 0 | 0.4680 (23,400/50,000) |
| 1 | 0.4944 (24,722/50,000) |
| 2 | 0.4985 (24,924/50,000) |
| 3–8 | **0.4987 (24,933/50,000)** — saturated at D = 3 |

Misses at D = 8: **25,067/50,000 (50.1%)**. Smallest H misses:
1, 3, 7, 9, 15, 19, 21, 25, 27, 33, 37, 39, 43, 45, 51, 55, 57, 63, 69, 73,
75, 79, 87, 93, 97.
Misses by `n mod 3`: 0: 15,491; 1: 9,576; 2: **0**. Misses by size:
<1000: 250; 1000–9999: 2,264; ≥10000: 22,553.

The F-tree rescues only **1,533** of 26,600 baseline misses (odd n):
1,176 multiples of 3 and 357 of the `n ≡ 1 mod 3` baseline misses.

### H_orb — F-tree contains a smaller node (odd n ≤ 100,000)

| D | hit rate |
|---|---|
| 1 | 0.0164 (819/50,000) |
| 8 | **0.0249 (1,243/50,000)** |

Misses at D = 8: 48,757/50,000. Smallest H_orb misses: 1, 3, 5, 7, 9, 11,
13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49.
The F-tree almost never contains a smaller node — the "downhill move between
orbits" via F is rare; the H hits come almost entirely from tree nodes
`w > n` lying on smaller T-orbits, not from smaller tree nodes.

## 3. The failure classes (exact obstruction)

**Class A — multiples of 3 (15,491 of 16,667 odd multiples of 3 still miss).**
Rescue rate falls with the 3-adic valuation `v3(n)`:

| v3(n) | rescued |
|---|---|
| 1 | 940/11,111 (8.5%) |
| 2 | 185/3,704 (5.0%) |
| 3 | 39/1,235 (3.2%) |
| ≥4 | 12/617 (1.9%) |

The deeper the 3-adic valuation, the harder the rescue. The F-tree's M2/F3
preimages of `n` are indexed by `e' = 1..v3(n)` with `m' = 3^e'·B = n`, but
their `minOrig` values stay ≥ `n` for the overwhelming majority.

**Class B — `n ≡ 1 mod 3` baseline misses (9,576 of 9,933 still miss).**
Only 357 (3.6%) are rescued by the F-tree at any depth ≤ 8. These are the
`n` whose T-ancestor tree never reaches a smaller orbit and whose F-tree
nodes all have `minOrig ≥ n`.

**Smallest failures (proved complete misses, all depths, no table bound):**
`n = 3, 7, 9, 15, 27`. Proof shape (shown here for 27; the others are the
same argument on a smaller union): a hit needs `w ∈ B^F_D(27)` with
`minOrig(w) < 27`, i.e. `w ∈ ⋃_{m<27} O(m)`. The odd nodes of that union
above 27 are exactly `{29, 35, 53}`; their F-orbits are `{7,3,1}`,
`{17,3,1}`, `{13,3,1}` — none contains 27. The odd union nodes below 27 have
F-orbits inside `{1,3,5,7,9,11}` — none contains 27. Hence no node of
27's F-tree at ANY depth lies on a smaller orbit. Its depth-1 preimages are
exactly `{55, 73, 97, 109, 129, 145, 171, 193, 257}` (closed forms and table
agree).

**Table-independence of the small misses:** the 10 smallest H misses have
ZERO beyond-table depth-1 preimages to `10^8` (exact closed-form
enumeration: LemmaA family + M2/F3 closed forms over every `e' = 1..v3(n)`
and every 3-split, each candidate verified by direct `F_step`). Their miss
status is not a table artifact at depth 1.

## 4. Killer-step test cases (n = 27, 111, 159)

| n | baseline | H | H_orb |
|---|---|---|---|
| 27 | MISS (`minOrig = 27`) | MISS (no witness, all depths — §3) | MISS |
| 111 | MISS (`minOrig = 111`) | HIT depth 1: `w = 27`, `m = 27` (`F(27) = 111`) | HIT depth 1: `w = 27` |
| 159 | MISS (`minOrig = 159`) | HIT depth 1: `w = 111`, `m = 111` (`F(111) = 159`) | HIT depth 1: `w = 111` |

Note the witnesses use `m = w` (the tree node is itself smaller than `n`);
the meeting point is the smaller orbit's own node. 27 is the killer case:
its exit step `159 → 607`-style ballooning is irrelevant here — its F-tree
simply never touches a smaller orbit.

## 5. What this means for the sweep

- The backward F-tree is NOT a general coalescence subroutine: it closes
  ~half of odd `n ≤ 100,000` and saturates at depth 3. The other half needs a
  different meeting mechanism (not a deeper F-tree search — depth 4–8 adds
  nothing within the table).
- The operative obstruction is the pair (Class A, Class B) above, with the
  `v3` gradient inside Class A. Any uniform coalescence claim must handle
  `n ≡ 0 mod 3` with large `v3(n)` and the `n ≡ 1 mod 3` baseline misses.
- `n = 27` is the sharpest single obstruction: a complete, proved miss.
  The 27-orbit chain `27 → 111 → 159 → 303 → 81 → 15 → 7 → 3 → 1` shows
  F-iteration does close 27 — but by going UP through larger origins first,
  not by the backward tree hitting a smaller orbit.

## 6. Secondary: backward-measure falsification (original brief)

Families `LIN: Φ(n) = a·n + b·s(n) + c·g(n) + d·t(n)` and
`LOG: Φ(n) = a·log2(n) + b·s(n) + c·g(n) + d·t(n)` (with `s = v2(n+1)`,
`g = v2(3^s·u−1)`, `t = v2(n−1)`), coefficients on a small grid, replayed
over 99,999 F-steps + 50,001 E0-steps (`N = 200,000`) plus the killer steps
`159 → 607`, `111 → 159`, `27 → 31`. **Both families falsified:** best
min-gap 0 attained only by the zero coefficients; every nonzero candidate
has a killer edge; smallest killer overall is the F1 edge `3 → 1`.
Asymptotic obstruction: the Mersenne LemmaA chain (`w = 2^(2k)−1 →
2^(2k−1)−1`) drives the LIN gap to `−∞` for `a > 0`; the U1d M2 chain
(`m'/n → ∞` like `(3/2)^s`) drives the LIN gap to `−∞` for `a < 0`.
Script: `backward_measure_search.py`; log: `measure_results.txt`.

## 7. Methods, bugs found, and reproduction

- `minOrig` by vectorized forward walks from every `m ≤ 3,000,000`
  (350 vector steps). F-table by direct `F_step` on odd `w ≤ 3,000,000`
  (1,449,103 in-table edges; 50,894 odd `w` with `F(w)` outside the table).
  H and H_orb by min-propagation DP over the inverted F-table (layers 0–8).
- Bugs found and fixed during this run (see script headers for details):
  (a) `best[2] = 1` must be preset (walk 1 is deactivated but `O(1) =
  {1,2}`); (b) the H DP must propagate `min best` over the tree, not the
  boolean `best[w] < w` — the boolean version over-reported hits (it
  claimed `n = 27` hits at D = 1 via `w = 193` with `best[193] = 171`,
  but 171 is not < 27); fixed version validated by an explicit-BFS
  differential test (0 mismatches on both H and H_orb at small scale);
  (c) the closed-form M2/F3 preimage enumeration must range over every
  `e' = 1..v3(n)` and every 3-split of `M` (`u'` need only be odd, not
  3-free) — the earlier version missed 6 of the 9 depth-1 preimages of 27.
- Reproduce: `python3 hitting_search.py` and
  `python3 backward_measure_search.py` in this directory (numpy only;
  ~1 min each on this VM). Logs: `hitting_results.txt`,
  `measure_results.txt`.

## 8. Scope and caveats

- No Lean claim is made anywhere in this PR; no lake build is needed or
  run (computational census only). No Palomar submission, no upstream fc PR.
- Hit rates are exact within the stated bounds (`D ≤ 8`, `N_F = 3,000,000`,
  `V_MAX = 3,000,000`). Beyond-table preimages could in principle rescue
  some misses; the depth-1 closed-form check to `10^8` shows the 10
  smallest misses have no beyond-table depth-1 preimages, and ≥ 2-round
  preimages beyond `N_F` are not enumerated (stated gap, not a hidden one).
- F is the cell-1 iterated-bridge step; `F0` (exit step `E0`) is used in the
  secondary descent script only. The primary hitting census uses the F-tree
  as the search mechanism, per the reframe.
