# Kill job 118 — one-halving uniform return: KILLED

Status: **KILLED — no uniform return bound exists at the one-halving exit.**
The first return at `p` never comes on an entire one-halving family with
`D(n) → ∞`, and the return delay grows without bound on a control family
with `D(n) = 1`. No Collatz proof is claimed.

## Pinned vocabulary

`T` is the shortcut map (`x/2` even, `(3x+1)/2` odd). Inverse letters are
`E(x)=2x` and `O(x)=(2x-1)/3`, with `O` legal only at `x≡2 (mod 3)`.
A *one-halving live* input is `n=2^r·u−1` with `r≥2`, `u>0` odd,
`3^r·u≡3 (mod 4)`; its climb endpoint is `y=T^r(n)=3^r·u−1`, its
one-halving vertex is `h=y/2` (odd), and its one-halving exit is
`p=T(h)=(3h+1)/2=T^{r+2}(n)`. The fresh seeds above `p` are
`s_k=(2^{2k+1}p−1)/3=4^k·h+(4^k−1)/3` (`k≥1`); `s_0=h` is the
through-branch. `D(n)` is the ATLAS-DEPTH minimum meeting depth:
`min max(i,j)` over `0<m<n` with `T^i(n)=T^j(m)`, or `∞` if none.
A *return at p* is a meeting with a smaller orbit at the exit `p`;
its depth is the max-clock `R_p(n)=max(r+2, j_p)`, where
`j_p=min{j : ∃m<n, T^j(m)=p}` (∞ if no such `m`). The sum-clock
`(r+2)+j_p` gives the same verdicts below (`∞` stays `∞`; the control
gap is `2r+4` instead of `r+2`).

## The exact quantified claim

`∃ k, ∀ one-halving live n: R_p(n) ≤ D(n) + k` — the first return at the
one-halving exit happens within a fixed number of steps of the global
first meeting depth, uniformly over the one-halving lane.
**Verdict: FALSE.**

## Smallest counterexample

`n = 27` (`r=2, u=7`): `y=62`, `h=31`, `p=47`. `D(27)=59` (the orbit
first drops below `27` at depth `59`, value `23`; no earlier meeting).
But **no `m<27` ever reaches `p=47`**: `R_p(27)=∞`. Hence
`R_p(27) > D(27)+k` for every `k`. The claim fails at the first member
of the family below, not at some remote parameter.

## The family — `D(n) → ∞` with no return at all

Family F: one-halving, `3^{r+1} ∣ n`, `u` minimal positive (CRT:
`3^r·u≡3 mod 4`, `2^r·u≡1 mod 3^{r+1}`). Then `v₃(n) ≥ r+1` and
`3 ∤ u`. Members `r=2..6`:

| `r` | `u` | `n` | `p` | `D(n)` | first meeting | `R_p(n)` |
|---|---|---|---|---|---|---|
| 2 | 7 | 27 | 47 | 59 | first drop at 23, depth 59 | ∞ |
| 3 | 233 | 1863 | 4718 | 11 | `m=1179`, `T^11(1863)=T^4(1179)=1991` | ∞ |
| 4 | 319 | 5103 | 19379 | 13 | first drop, depth 13 | ∞ |
| 5 | 1253 | 40095 | 228359 | 17 | `m=36127`, `T^17(40095)=T^1(36127)=54191` | ∞ |
| 6 | 991 | 63423 | 541829 | 18 | first drop, depth 18 | ∞ |

**`D(n) → ∞` (proved lower bound).** The debt lemma (ATLAS-DEPTH,
PIN — written proof, see below) says a meeting at `T^i(n)` on the
climb (`i ≤ r`) needs `t > i+v₃(n)` odd steps on the smaller arm.
If `max(i,j) ≤ r` then `i ≤ r` and `t > i+v₃(n) ≥ r+1`, so
`j ≥ t > r ≥ max(i,j)`, contradiction. Hence **`D(n) > r`** for the
whole family, so `D(n) → ∞` as `r → ∞`. (The computed values
`59, 11, 13, 17, 18` are all `> r`; the beyond-`p` meetings cap the
computed values in this range, but the lower bound is what goes to ∞.)

**`R_p(n) = ∞` (proved at `r=2..6`, exact replay).** For each member,
every forward orbit of every `m<n` was walked to `1`; `p` never
appears. Orbits are deterministic and end at `1` (then cycle `{1,2}`),
so no `m<n` ever reaches `p`. Cross-checked by M11's exact
`min_pred(p,s)` DFS: `min_pred(p,s) ≥ n` for `s=0..12` at `r=2,3,4`,
with equality only at `s=r+1` attained by `n` itself (the greedy
reverse chain `O·E·O^r` from `p` lands at `n`).

## The mechanism — why no return comes (two-run exclusion, all `r`)

Every return at `p` goes through `h` or a fresh seed `s_k`, `k≥1`.
Through `h`: reaching `h` needs reaching `y` first (`h≡1 mod 3`, so
its only preimage is `2h=y`), and the debt lemma forces
`t > r+v₃(n) ≥ 2r+1` odd steps there. From the seeds, the two-run
family `E^j·O^t` is excluded for all `r` (K16 method, Lemma A:
a win needs `2^t ≤ n`):

* **Sterile seeds (`k≡2 mod 3`).** `s_k ≡ h+k (mod 3)` and `h≡1 mod 3`,
  so `3 ∣ s_k`. Then `2^j·s_k+1 ≡ 1 (mod 3)` is never `0 mod 3^t`:
  no legal word at any `t`, any depth. (Lean `sterile`.)
* **Seed `k=1` (closed form).** `s_1+1 = 2·3^r·u`, so `v₃(s_1+1)=r`
  exactly. For `t ≤ r`, `j(t)=0` and
  `m(t)+1 = (2/3)^t(s_1+1) = 2^{t+1}·3^{r−t}·u`, decreasing in `t`,
  with closest approach `m(r)=2n+1` — still loses by a factor 2.
  For `t ≥ r+1`, the lift forces `2^j≡1 (mod 3^r)` (order
  `2·3^{r−1}` of `2 mod 3^r`; `j≠0` since `s_1+1 ≢ 0 mod 3^{r+1}`),
  so `j(t) ≥ 2·3^{r−1}` and the endpoint explodes:
  `m+1 > 2^{2·3^{r−1}}·n^{0.415} > n+1` for the minimal-`u` family
  (`n < 12·6^r`; base cases `r=2,3` by arithmetic, ratio grows after).
  Computed jumps: `j(r+1)=12, 18, 108, 162, 972` for `r=2..6`.
* **Seeds `k≥3`.** `v₃(s_k+1) ≤ r`; in the `j=0` window
  `m(t)+1 ≥ (2/3)^r(s_k+1) > (13/27)·4^k·(n+1) ≥ 30(n+1)`, so
  `m > 30n` throughout the window. Beyond the window `j(t)` jumps;
  the exact `j(t)` tables at `r=2..6` are replay-certified
  (e.g. `r=2, k=3`: `j=1, 5, 11, 29`, closest `m=2673` at `t=1`).

## Control G — the return delay is the debt, even when `D(n)` is trivial

`n = 3·2^r−1` (`r` even, `u=3`): `D(n)=1` via `m₀=(2n−1)/3`,
`T(m₀)=n`, but the return at `p` comes only through `n` itself:
`j_p=r+3` (witness `m₀`), `R_p(n)=r+3`, gap `R_p−D = r+2 → ∞`.

| `r` | `n` | `D(n)` | `j_p` | witness | `R_p(n)` | gap |
|---|---|---|---|---|---|---|
| 2 | 11 | 1 | 5 | 7 | 5 | 4 |
| 4 | 47 | 1 | 7 | 31 | 7 | 6 |
| 6 | 191 | 1 | 9 | 127 | 9 | 8 |
| 8 | 767 | 1 | 11 | 511 | 11 | 10 |

So the uniform bound fails in two independent ways: on F the return
never comes while `D(n) → ∞`; on G the return comes but lags `D(n)`
by an unbounded amount while `D(n)=1`. The two-halving control
(ATLAS-DEPTH: `D(n)=r+2`, return exactly at `D(n)`) is the case where
the bound holds — the one-halving lane is genuinely different.

## What survives

* The detour-chooser program (M16): untouched, and sharpened — the
  chooser cannot rely on any uniform depth bound at `p`; it must
  search per input. (K106 asks whether that search needs unbounded
  lookahead; this kill is consistent with, but does not prove, that.)
* Multi-alternation detours and other meeting points (items 31–40):
  untouched. Route 3's detour (PR #41) exists on its branch.
* The two-halving control and the debt lemma itself: the debt lemma is
  the instrument of the kill, not its victim.
* A uniform bound at a *different* meeting point, or a bound with
  `k` depending on `r` (e.g. `k=2r`): not addressed; the claim killed
  is the fixed-`k` uniform bound at `p`.

## What is NOT claimed

* **Uniform `R_p(n)=∞` for all `r` is NOT proved.** `R_p=∞` is proved
  at `r=2..6` (exhaustive forward orbits). The two-run exclusion holds
  for all `r` (above). The multi-run uniform statement — a uniform
  lower bound on `m(s_k,s')` for non-sterile seeds at arbitrary odd
  depth — is the M11 open gap, restated: it is NOT closed here.
* **The debt lemma is a PIN**, not a Lean theorem: ATLAS-DEPTH gives
  the written shadow proof; Lean checks the scaled pre-cut bound, the
  integral-tail nonnegativity, the final slope payment, and the
  two-halving family, but the glue identifying an arbitrary orbit's
  shadow is not kernel-checked. The `D(n) > r` lower bound is
  conditional on it.
* **`D(n)` and `R_p(n)=∞` are replay-certified, not Lean.** The Lean
  file certifies the two-run lemmas, the sterile theorem, the seed
  valuations, the `r=2` tables, the `r=3` `k=1` rows, and the
  conditional jump lemmas (standard axioms only). The exhaustive
  orbit checks (26 to 63422 orbits each) are exact arithmetic in the
  replay, not kernel-checked.
* No claim about other branches, other seeds `k≥4` beyond the
  replayed tables, or words with more than two runs from a seed except
  through the `min_pred` cross-check at `r≤4, s≤12` and the exhaustive
  `R_p` check at `r≤6`.

## Verification

* Replay: `python3 research/backward-k118-one-halving-uniform-return/k118_replay.py`
  (exit 0, ~2s). Checks family F `r=2..6` (`D(n)` exact, `R_p(n)=∞`
  exhaustive, `min_pred` cross-check, two-run tables for `k=1,2,3`,
  `k=1` closed form + jump bound, sterile `k=2`) and control G
  `r=2,4,6,8`.
* Lean slice: `lean K118OneHalving.lean` (bare Lean 4.35.0-rc2,
  `import Lean` only; exit 0, no errors, no sorry). Axioms:
  `two_run_t_bound`, `least_j_bound` `[propext]`;
  `sterile`, `jump_endpoint_s1`, `jump_endpoint_s3`
  `[propext, Quot.sound]`. Full-repo lake build pending CI.
* Built on PR #41 (`research/fresh-branch-inverse-spray`, head
  `ac09c85`), ATLAS-DEPTH (`D(n)` definition, two-halving control,
  debt lemma), M11 (sterile seeds, `min_pred`, `D(27)=59`), K16
  (two-run method, Lemmas A/B, jump-lemma pattern), and batch-1
  ledgers (PR #46 Python replay, PR #48 `.mjs` replay). No clock
  census is rerun.

## Kill ledger entry

* **Claim:** `∃ k, ∀ one-halving live n: R_p(n) ≤ D(n) + k`.
  **Verdict: FALSE.**
* **Smallest counterexample:** `n=27`: `R_p(27)=∞`, `D(27)=59`.
* **Symbolic obstruction:** the debt lemma (`t > i+v₃(n)`) blocks
  meetings on the climb and at `h` below `r+v₃(n)`, while the fresh
  seeds sit above `n` with `v₃(s_k+1) ≤ r`: the two-run family from
  every seed comes within at best `2n+1` (seed `k=1`, `t=r`) and then
  jumps (`j ≥ 2·3^{r−1}`) and never comes back; the `k≡2 mod 3`
  seeds are sterile; and the exhaustive check shows no multi-run
  return either at `r=2..6`.
* **Surviving routes:** M16 detour-chooser (per-input search, no
  uniform depth); multi-alternation detours; other meeting points;
  the two-halving control (bound holds there, `k=0`).
* **Evidence type:** exact arithmetic replay (exit 0) + written proof
  (debt-lemma bound, seed valuations, `k=1` closed form + jump) +
  Lean slice (two-run lemmas, sterile theorem, `r=2` tables,
  conditional jump lemmas; standard axioms, zero sorry).
