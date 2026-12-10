# Kill ledger (first batch: 1, 16, 81)

Built on PR #41 (`Svyable/collatz#41`, head `ac09c85`). No clock census rerun. This ledger records only the three requested jobs.

Notation (PR 41 / prompt): `E(x)=2x`, `O(x)=(2x-1)/3` (legal iff `x≡2 mod 3`), `n=2^r*u-1` (`r>=2`, `u>0` odd, `3^r*u≡3 mod 4`), `h=(3^r*u-1)/2`, `p=T(h)`, fresh seed `q_k=4^k*h+(4^k-1)/3`. For fixed `q,s`, `E^j O^s` is legal iff `2^j*q ≡ -1 (mod 3^s)`. When `3∤q` the least legal `j` is unique mod `2*3^(s-1)` and the least-`j` endpoint is `m+1=(2/3)^s(2^j*q+1)` (smaller `j` means smaller endpoint; if least `j` loses, every `j` loses).

## Job 1 — pin `u` first (quantifier swap)

**Exact quantified claim under test.** For every live one-halving input `n` (equivalently every admissible pinned `u,r`), there exists a fresh-branch detour word `w` with a smaller source `m<n` meeting `p=T^{r+2}(n)`.

**Smallest counterexample / symbolic obstruction.**
- *Quantifier kill (logical/written):* PR 41 Route 1/3 chooses `u` after the word by CRT ("solve for `u`…"), proving family existence (`∃w ∃u` in that form), not the pinned-input claim (`∀ admissible u,r ∃w`).
- *Pinned-input obstruction (arithmetic replay, this branch/budget):* exhaustive fixed-`n,t` fresh-branch search (`t<=10`, residue-dominance pruning, same first-exit branch as PR 41; extended to `t<=16` for the first three) finds no witness for `n=7 (u=1,r=3,p=20)`, `n=11 (u=1,r=2,p=20)`, `n=27 (u=7,r=2,p=47)`. PR 41 census context: 539/625 eligible odd starts `<5001` have no witness in that searched family (`t<=10`).

**Broader routes surviving.** Larger `t`; other meeting points than first exit `p`; other branches than fresh `E^{2k}O` from `p`; other forward vertices; or a different proof strategy. No claim these `n` lack any detour.

**Evidence type.** Logical/written + arithmetic replay (`node research/fresh-branch-inverse/kill-ledger-1-16-81.mjs`).

## Job 16 — exclude every `t` in `E^j O^t` on one live branch

**Exact quantified claim under test.** On some pinned live branch, there exists `t>=1` and `j>=0` with `E^j O^t` legal from a fixed fresh seed and endpoint `m<n`.

**Smallest counterexample / symbolic obstruction (uniform exclusion, all `t`).** Pin `n=7, r=3, u=1, p=20, h=13, k=1`, fresh seed `q_1=53` (`v_3(q_1+1)=3`).

Size gate: `m<n` iff `2^j < (3/2)^t*(n+1)/q_1 - 1/q_1`, i.e. `j < t*log2(3/2)+log2(8/53) = 0.58496*t - 2.7279`.

- `t<=3`: least legal `j=0` because `q_1 ≡ -1 (mod 3^t)`, but endpoints are `m=35,23,15` (all `>=7`).
- `t>=4`: `j=0` is illegal because `3^4 ∤ (q_1+1)`. The size gate forces `j < -0.388 (t=4)`, `<0.197 (t=5)`, `<0.782 (t=6)`, etc., so only `j=0` is size-feasible until far larger `t`; but the least legal `j` is already `36 (t=4, mod 54)`, `144 (t=5, mod 162)`, `306 (t=6, mod 486)`, `792 (t=7, mod 1458)`, `792 (t=8, mod 4374)`, `9540 (t=9, mod 13122)`, ..., all far above the size bound. Since least legal `j` minimizes the endpoint, every other legal `j` also loses.

Therefore every `t>=1` in `E^j O^t` is excluded on this live branch.

**Broader routes surviving.** Other word shapes on the same seed (`E^j O^s E^l O^t ...`, Route 2 detours); other fresh seeds `q_k`; other meeting points/branches; other `n`. Exclusion is only for two-run `E^j O^t` on `q_1` of `n=7`.

**Evidence type.** Written proof from exact size+valuation+least-residue argument; arithmetic replay for least-`j` values (`node research/fresh-branch-inverse/kill-ledger-1-16-81.mjs`).

## Job 81 — intersect surviving charts with pinned Residual11

**Exact quantified claim under test.** PR 41 surviving charts/winning witnesses overlap the pinned Residual11 frontier, so raw PR 41 coverage counts are relevant there.

**Smallest counterexample / symbolic obstruction.** Pinned Residual11 (Principia `11eed2df36508618af4ec2a3df933af752e8d6d2`, `research/PROFILE214-BRIDGE.md`): `Residual11 B := Residual4 B ∧ ¬ Class11 B`, `Residual4 B := test4 (B/144)=false`. One-family domain is `B ≡ 10 (mod 144)` (`B=10+144*k`); Class11 requires `B=10+144*(12374+19683*t)`.

PR 41 charts are affine in `n`-space and miss `B`-form (necessary for this pinned one-family parameterization):
- `239%144=95`, `167%144=23`, `911%144=47` (first stratified witness/meet)
- `48614395%144=139`, `42631167%144=111`, `82036793%144=137` (Route 3 family, `q=0`)
- Progression strides `46656` and `76527504` are `≡0 (mod 144)`, while bases are `95,139 (mod 144)`; hence no member of `239+46656*q` or `48614395+76527504*q` is of `B`-form.

PR 41 already states "No claim of ... Residual11 overlap...".

**Broader routes surviving.** A chart is relevant only after an explicit map into pinned one-family parameter `B` and a check of `S ∩ Residual11` (PROFILE214 "Next"). No such map/certificate is provided by PR 41.

**Evidence type.** Written congruence proof; arithmetic replay of residues (`node research/fresh-branch-inverse/kill-ledger-1-16-81.mjs`).

## Summary

- **1:** quantifier swap killed as an implication of PR 41; pinned-`u` universal claim unsupported (smallest pinned no-witness candidates `n=7,11,27` in this branch/budget).
- **16:** `E^j O^t` ruled out for all `t` on live branch `n=7, q_1=53` by exact size-vs-valuation/least-residue gate.
- **81:** PR 41 survivors have empty intersection with pinned Residual11 domain by residue class; raw coverage does not transfer.

No Collatz proof claim. No uniform descent bound claim.
