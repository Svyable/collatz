# Kill ledger, batch 2: items 2, 17, 82

Stacked on batch 1 (PR #46, `research/kill-ledger-1-16-81`), which builds on
PR #41 (`ac09c85`). Vocabulary (`T`, `E`, `O`, live `(r,u)`, `n`, `h`, `p`,
fresh seed `q_k`) is as in batch 1's `KILL-LEDGER.md`. Targeted exact replay
only; no census.

## Item 2 — a selector seeing only `u mod 3` (even granted `r`) cannot choose

**Claim killed.**
`∃ Σ depending only on (r, u mod 3) outputting one letter-template w such
that for every live (r,u), w applied from p wins (endpoint 0<m<n meeting p
with the fresh prefix E^{2k}O, k≥1).`
Item 2 only grants the selector `u mod 3`; we grant it `r` as well, so the
kill is stronger. A template wins at a given live input iff it lies in that
input's finite winning-template set `W(r,u)` (the reverse words from `p` to
the finitely many `m<n` whose `T`-orbit hits `p`, with fresh prefix).

**Smallest pinned pair found.** `(r,u)=(3,9)`, `n=71`, and `(3,57)`,
`n=455`: same selector key `(3, 0)`, both winnable, but
`W(3,9) = {EEOOOOOO}` (singleton) and `EEOOOOOO ∉ W(3,57)` with
`|W(3,57)|=149` — the sets are disjoint. (Third same-key input
`(3,45)`, `n=359`, shares the singleton template, so `u=57` is the first
same-key input that breaks it.) Whatever single template `Σ(3,0)` outputs,
it fails at least one of the two inputs. Hence no such selector wins on all
live inputs, and win-status is not determined by `(r, u mod 3)`.

**What survives.** Selectors seeing more of `u` (item 3's `u mod 3^r`, item 4's
next digit — untested, expected to fail by the same disjointness pattern at
higher precision), selectors outputting templates depending on `p` itself,
and multi-template/adaptive rules. Nothing here bounds how much of `u` a
successful selector must read.

**Verification:** written proof (finiteness of `W` + disjointness) + exact
arithmetic replay enumerating `W` for the two pinned inputs by forward-orbit
classification (hit `p`, or repeat a value before `p`). Not Lean, not a census.

## Item 17 — one doubling block after the seed is not enough at `n=239`

**Claim killed.**
`On the pinned branch (r,u)=(4,15) (n=239, q_1=2429), ∃ a,b,c≥0 with
O^a E^b O^c (at most one E-block after the seed) legal from q_1 and endpoint
m<239.`
This extends item 16 (the `a=0` row) to the whole one-block family.

**Obstruction.** From `q=2429`, `v_3(q+1)=5`, so a leading `O^a` is legal iff
`a≤5`, landing on `x_a = 2429, 1619, 1079, 719, 479, 319` — all `>239` already
at `c=0`. For the trailing run `O^c`: `c≥8` is impossible for a win by the
uniform `m+1≥2^c` bound; for `1≤c≤7` and each `a≤5` the least legal `b`
(endpoint grows in `b`) loses — e.g. row `a=5` (closest call, `x_5=319`):
`b = 1,1,13,31,85,247,247` for `c=1..7`, all endpoints `>239`; the full
`6×7` table is in `replay.py`. So no word with ≤1 `E`-block after the seed
wins, at any run lengths.

**What survives — and is needed.** Two `E`-blocks after the seed do win on
this branch: `O⁵E O²E O³` reaches `m=167` (batch 1). So the second block is
not decorative; this branch certifies that one-block-after-seed templates
are insufficient in general, while `a=0` (item 16) was only the subcase.

**Verification:** written proof (legal-`a` bound, least-`b` reduction,
`2^c` uniform bound) + exact arithmetic replay of the `6×7` least-`b` table
and the two-block witness. The `167/239` meeting progression is already
Lean-certified in PR #41; the exclusion table is not Lean.

## Item 82 — `j=640` preserved as the universal sparse-transfer regression

**Claim preserved as false (regression).**
`∀j, B(j)=3178+4608j sparse (pinned S) ∧ Adjacent-covered(j) ⇒
B0(j)=298+432j sparse.`
At `j=640`: `k=22+32j=20502`, `B=2952298` is sparse and in pinned
Residual11, `j≡0 (mod 64)` is on the original adjacent rays, yet
`k0=2+3j=1922`, `B0=276778` is **not** sparse. Any future proof attempt of
universal sparse transfer must fail this pinned point; it is kept as a
regression constant, not rediscovered by search.

**Exact pinned facts** (upstream @ `11eed2d`, decoded request table SHA-256
`43684ded…1e5` asserted internally by the decoder):
`B`'s live request is ray 1724, `t=0`, source `738075`, no drop within its
20-step bit horizon; `B0`'s only request is ray 0, `t=1921`, source
`1107111`, dropping at step 13 to `886690`. Residual flags at `B`:
`l=r=bl=br=al=ar=cls=false`, `residual=true`, clock `H=22`, wallet `15`.
The adjacent arms from `4525+6561·640` and `4526+6561·640` meet at
`1773380` in six steps each — the meeting is real, the transfer is not.

**What survives.** Transfer on subclasses excluding `j=640`'s ray
(`j≡0 mod 64` already fails), direct coalescence of the original arms
(gate-free route), and rank-paid gates with an independent certificate at
`B0`. Item 81's mod-4 obstruction is separate: `B` here is a sparse parent
(`≡10 mod 144`), not a PR #41 live source.

**Verification:** arithmetic replay, two layers — (i) this batch's
`replay.py` rechecks the in-repo arithmetic (keys, meeting point, the three
named source drops/horizon) exactly; (ii) the table-dependent sparse/residual
flags come from the existing hash-asserting decoder
`scripts/principia_residual_gate_witnesses.cjs` run against the pinned
upstream `TriplingMersenneSupport.lean` (sha256
`7a38fe01…a6132092bf551352b34e19a38`); that file is not vendored, so layer
(ii) is pinned-input replay, not CI. Not Lean.

## Ledger summary

| item | quantified claim | verdict | witness / obstruction | verification |
|---|---|---|---|---|
| 2 | selector on `(r,u mod 3)` always wins | **false** | `(3,9)` vs `(3,57)`: same key, `W` disjoint (`{EEOOOOOO}` vs 149 templates) | written + replay |
| 17 | one `E`-block after seed suffices at `n=239` | **false** | `6×7` least-`b` table all lose; `c≥8` bound; winner needs 2 blocks | written + replay |
| 82 | universal sparse transfer `B(j)→B0(j)` | **false at `j=640`** | `B=2952298∈S∩Residual11`, `B0=276778∉S` | replay (pinned table) |

Replay: `python3 research/kill-ledger-2-17-82/replay.py`
(table-dependent 82 flags: `node scripts/principia_residual_gate_witnesses.cjs <pinned TriplingMersenneSupport.lean>`).
