# Kill ledger, batch 1: items 1, 16, 81

Built on PR #41 (`research/fresh-branch-inverse`, head `ac09c85`). No clock
census is rerun: every entry below is a pinned counterexample, a uniform
bound, or a congruence obstruction, with targeted exact replay only.

## Pinned vocabulary

`T` is the shortcut map (`x/2` even, `(3x+1)/2` odd). Inverse letters are
`E(x)=2x` and `O(x)=(2x-1)/3`, with `O` legal only at `x≡2 (mod 3)`.
A *live* pair is `r≥2`, `u>0` odd, `3^r u≡3 (mod 4)`; its input is
`n=2^r u−1`, its one-halving vertex is `h=(3^r u−1)/2`, and
`p=T(h)=(3^{r+1}u−1)/4`, reached from `n` in `r+2` steps. The fresh seed
at index `k≥1` is `q_k=E^{2k}O(p)=(2·4^k p−1)/3`. A *winning detour* below
means: a legal inverse word from `p` (through some `q_k`, `k≥1`, when
*fresh* is stated) whose endpoint `m` satisfies `0<m<n` and meets `n` at
`p` under `T`. For a two-run word `E^jO^s` from a fixed seed `q`, legality
is `2^j q≡−1 (mod 3^s)` (impossible if `3∣q`), and then
`m+1=(2/3)^s(2^j q+1)`, strictly increasing in `j`; so the least legal
`j_s` decides the whole family at that `s`. If `3^s∣(2^j q+1)` then
`m+1=2^s·((2^j q+1)/3^s)≥2^s`, uniformly in `j`.

## Item 1 — pin `u` first: a live input with no winning fresh detour at `p`

**Claim killed.**
`∀ live (r,u), ∃ k≥1, ∃ legal inverse word w from q_k:
0 < w(p) < n ∧ T^{|w|+2k+1}(w(p)) = p.`
(Choosing `u` after the word, as in PR #41 Route 2/3, proves the
`∃`-word-`∀`-on-a-class statement, not this one.)

**Smallest counterexample.** `(r,u)=(3,1)`, `n=7` — the least live input:
`n=1,3,5` fail liveness (`r=1`; `r=2,u=1` gives `3^r u≡1 (mod 4)`).
Here `h=13`, `p=20`. No `m<7` reaches `p` at all, so no fresh word (of any
length, any alternation pattern) can win at this meeting point:

| `m` | orbit under `T` until the `{1,2}` cycle |
|---|---|
| 1 | `1→2` |
| 2 | `2` |
| 3 | `3→5→8→4→2` |
| 4 | `4→2` |
| 5 | `5→8→4→2` |
| 6 | `6→3→5→8→4→2` |

None of these orbits contains `20`, and once an orbit reaches `2` it stays
in `{1,2}`. Hence item 1's claim is false already at the first live input.

**What survives.** This kills the meeting point `p` for this pinned input,
not detours in general: meeting at an earlier/later vertex of `n`'s orbit
(items 31–40), or anchoring the inverse search anywhere else, is untouched.
Other pinned inputs do win through `p` (e.g. item 16's branch). Note the
`k=0` branch also fails here — the obstruction is that *no* smaller
preimage of `p` exists, not freshness.

**Verification:** written proof (finite orbit table) + exact arithmetic
replay (`replay.py`, job 1). Not Lean.

## Item 16 — the whole two-run family `E^jO^s` ruled out on one live branch

**Claim killed.**
`∃ s≥1, ∃ j≥0: E^jO^s legal at q=q_1 on the pinned branch (r,u)=(4,15)
(n=239, p=911, q=2429) and endpoint m<n.`

**Symbolic obstruction.** `q+1=2430=2·3^5·5`, so `v_3(q+1)=5` and `j=0` is
least legal exactly for `s≤5`, with endpoints

| `s` | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| least `j_s` | 0 | 0 | 0 | 0 | 0 |
| `m` | 1619 | 1079 | 719 | 479 | 319 |

all `>239`, and every larger `j` is worse. For `s=6,7` the least legal
exponents are `j_6=162` (mod `486`) and `j_7=648` (mod `1458`); their
endpoints exceed `239` by an enormous margin (checked by exact
cross-multiplication `(2^j q+1)·2^s > 239·3^s` in replay). For `s≥8`,
legality gives `m+1≥2^s≥256>239≥m+1` if `m<239` — contradiction, uniformly
in `j`, with no cap on `j`. The case `s=0` ends at `q=2429>239`. So every
`t=s` in `E^jO^t` loses on this branch, settling the entire two-run family
from `q`.

**What survives.** The branch itself is live and wins with more
alternations: from `p` the word `E²O⁶E O²E O³` (seed `q_1`, then
`O⁵E O²E O³`) reaches `m=167<239`, and `T⁶(239)=T¹⁵(167)=911`. So the kill
is template-specific (one `E`-block, one `O`-block, unlimited lengths):
bigger seed indices, multi-alternation words, and other meeting points all
survive. This also shows the PR #41 fixed-input witness at `n=239`
genuinely needs its later doublings — no one-run completion exists, at any
run length.

**Verification:** written proof (least-`j` reduction + `2^s` bound) +
exact arithmetic replay of the `j_s` table and the 15-letter witness.
The `239`/`167` progression itself is already Lean-certified in PR #41
(`fixed_input_detour`); the new two-run exclusion is not Lean.

## Item 81 — PR #41 charts miss the pinned Residual11 frontier entirely

**Claim killed.**
`∃ PR #41 chart (a symbolic progression of larger sources n(q)) and q≥0
with n(q) ∈ S ∩ Residual11`, where `S` and `Residual11` are the pinned
upstream predicates (PrincipiaMathOrg/collatz-low-clocks @ `11eed2d`):
`Residual11 B := Residual4 B ∧ ¬Class11 B`,
`Residual4 B := test4(B/144)=false`, and `StepOn Residual11` quantifies
only over `B` with `S B`.

**Symbolic obstruction (covers every chart, named or bounded).**
Every live source has `n=2^r u−1` with `r≥2`, so `4∣2^r u` and
`n≡3 (mod 4)`. But pinned upstream `sparse_index` gives
`S c ⇒ c % 144 = 10`, hence `S c ⇒ c≡2 (mod 4)`. The two classes are
disjoint, so no live source lies in `S`, let alone in `S∩Residual11`:
the intersection is empty for the whole live class. For the two symbolic
charts named in PR #41 the obstruction is even visible mod 144:
`n=48614395+76527504q ≡ 139 (mod 144)` (Route 3) and
`n=239+46656q ≡ 95 (mod 144)` (fixed-input), neither `10`.

**Predicate-only warning.** `Residual11` *alone* is a different, weaker
predicate: `¬Class11` is automatic for live sources (Class11 requires the
`≡10 (mod 144)` form) and `Residual4` may hold pointwise. That overlap is
not the frontier, because `StepOn Residual11` only speaks about sparse
`B`. Raw coverage numbers for PR #41 charts therefore say nothing about
Residual11 shrinkage, and must not be upgraded.

**What survives.** A bridge anchored at a sparse parent
`B=10+144k≡2 (mod 4)` — necessarily via a non-one-halving parity word,
since live one-halving inputs are `≡3 (mod 4)` — or a PR #41-style meeting
transported onto a sparse parent's orbit at some other vertex. The
fresh-branch arithmetic at `p` is untouched; only its claimed relevance
to the Residual11 frontier is killed.

**Verification:** written proof conditional on the pinned upstream lemma
`TriplingSparsePivotWallet.sparse_index` (source inspection at the pinned
commit, not kernel re-audited here) + exact arithmetic replay of the
residues. Not Lean.

## Ledger summary

| item | quantified claim | verdict | smallest witness / obstruction | verification |
|---|---|---|---|---|
| 1 | `∀ live u, ∃` fresh winning detour at `p` | **false** | `(r,u)=(3,1)`, `n=7`, `p=20`: no `m<7` reaches `p` | written + replay |
| 16 | `∃j,s` winning `E^jO^s` from `q_1=2429` at `n=239` | **false** | `s≤5`: `j=0`, `m≥319`; `s=6,7`: `j=162,648`; `s≥8`: `m+1≥2^s>239` | written + replay (witness already Lean in PR #41) |
| 81 | some PR #41 chart meets `S∩Residual11` | **false** | live `n≡3 (mod 4)` vs `S⇒n≡10 (mod 144)`; charts `≡139, 95 (mod 144)` | written (pinned upstream lemma) + replay |

Replay: `python3 research/kill-ledger-1-16-81/replay.py`.
