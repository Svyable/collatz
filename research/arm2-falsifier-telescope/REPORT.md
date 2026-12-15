# Arm-2 invariant falsified + orbit-join telescope

Date: 2026-12-11. Author: Muse (subagent, for Sven).

## Verdict

1. **No `2/3 mod 8` invariant exists. The census absence was a cap
   artifact.** Uniform arm-2 words to the matching label
   `28601 + 41472j = 9B(j) − 1` exist on subclasses of both remaining
   residue classes, Lean-certified (`Arm2Falsifier.lean`, exit 0,
   axioms `[propext, Quot.sound]`, zero sorry, core-only):
   - `j = 512k + 227` (`j ≡ 3 (mod 8)`): word
     `OHOHHHHHODDPPPDDDDDDDPDPPDP`, 27 moves, counts
     D11 H6 O3 P7, intermediate stride valuation `E2` down to `−9`.
   - `j = 2048k + 1706` (`j ≡ 2 (mod 8)`): word
     `HHHOOHHOOHHPDDDDDDDPPPDDDPDPPDP`, 31 moves, counts
     D12 H7 O4 P8, `E2` down to `−11`, max intercept `119440970`.
   The mod-512 depth-≤35 census (`research/paid14-lemma-d-arm2`)
   pruned `e2 < −8` and `|B| > 5·10^7`; both words violate the `e2`
   cap (the `2 mod 8` word also the `B` cap). Bounded-search
   constraint, correctly labeled then; now falsified as an invariant
   candidate. No preserved predicate separates `2/3 mod 8`, because
   there is nothing to separate: every residue class mod 8 now has a
   uniform subclass word (`7` whole class; `5 mod 16`; `0,1 mod 64`;
   `4 mod 128`; `6` at `246 mod 256`, BFS-only; `3` at `227 mod 512`;
   `2` at `1706 mod 2048`).
2. **Telescope identity Lean-certified** (`Telescope.lean`, exit 0,
   standard axioms): a uniform orbit-join word's clock offset is
   exactly the stride-valuation difference `(Δv2, Δv3)`; stacked
   joins telescope (`telescope`, `prefix_offset`); a closed stack
   has total offset `0` (`closed_loop_no_asynchrony`) — pure orbit
   joins buy no net asynchrony, intermediate stride excursions are
   route choice that must be repaid. Arm-2 offset is forced:
   stride `6561 = 3^8` → `41472 = 2^9·3^4`, offset `(9, −4)`, hence
   `#P = #O + 4`, `#D = #H + 5` for every arm-2 word
   (`arm2_counts`). Both falsifier words check at `(9, −4)` by
   computation. A rank-paid comparison is not a `Move` word; the
   identity does not apply to it and does not bound it — different
   edge type, separate licence obligation.
3. **Exact residuals.** (a) No uniform word on the *whole*
   `j ≡ 2 (mod 8)` or `j ≡ 3 (mod 8)` class of length ≤ 101
   (exact `(A,B)` BFS, computational; seen 5,289,511 / 15,622,695
   states). Subclass density is `1/256` of the `2` class and `1/64`
   of the `3` class — mechanism exists, neighbourhood cover does
   not. (b) `j = 17587 ≡ 179 (mod 512)` is outside the `227 mod 512`
   subclass; its matching label remains open (no path ≤ 68, cap
   `10^14`, from overnight6). (c) `B(j) ∈ S` remains per-instance.
   (d) Shortestness of 27/31 over all refinements is computational
   (ball BFS, pruning soundness below), not Lean.

## Method: ball-refinement BFS

Validity of a word splits by CRT: H/O parity conditions constrain
`j` only 2-adically, P mod-3 conditions only 3-adically, so a word's
validity set is a 2-adic ball × a 3-adic ball. `arm2_ball_search.py`
tracks `(E2, E3, c, ball2, ball3)` exactly (`x_i(j) = 2^E2·3^E3·j + c`,
`c` a `Fraction`), refining the relevant ball per step, starting from
`j ≡ r (mod 8)`. This searches all dyadic *and* triadic refinements
at once — the census only tried dyadic subclasses mod 512, with caps.
Both falsifier words have trivial 3-adic ball (P conditions automatic,
`E3 ≥ 1` at P steps), so plain dyadic subclasses suffice.

Pruning (sound for existence ≤ depth; shortestness follows from BFS
depth order): remaining-steps bound `|d2+d3| + |d3| ≤ rem` for the
still-needed offset `(d2, d3)`; inverse-pair ban (adjacent inverse
pairs delete without shrinking the validity ball — the pair's own
condition is automatic); dominance (same `(E2,E3,c)`, contained
balls, no smaller depth). No caps on `E2`, `E3`, or intercept size.

Lean proof engineering: step identities are discharged by abstract
`linD/H/O/P` helpers from numeral `rfl` coefficient identities, and
division/mod side conditions once abstractly in `stepD/H/O/P`, so no
`omega` call sees large coefficients (the `246 mod 256` omega wall
does not recur; both files build in ~2 s each locally).

## Bridge intersections (arXiv × MSC)

Jobs, per Sven's stacking: **NT** (`math.NT`, MSC 11Bxx/11Nxx) —
arithmetic legality of orbit edges: parity/mod-3 conditions, stride
valuations, CRT ball splitting. **DS** (`math.DS`, MSC 37Pxx
arithmetic dynamics) — dynamics certification: label transport along
words, telescope as forced net offset. **CO** (`math.CO`, MSC 05Cxx)
— graph path/cut: word search as BFS on the affine-state graph,
dominance as cut pruning; probability chooses which cut to
investigate, not a count of crossed rows. **LO** (`math.LO`, MSC
03Bxx) — logic licence: which edges are licensed (orbit joins by
label invariance; rank-paid comparisons by a separate paid
certificate), exact bounded-vs-uniform labels. **OC** (`math.OC`,
MSC 90Cxx) — optimization: lowest maximum rank / shortest word /
smallest excursion as the objective, not word count. Intersections
that did work here: NT×CO (ball BFS), NT×DS (valuation telescope),
DS×LO (label transport vs paid-edge licence), CO×OC (dominance
pruning toward shortest words).

## Next flip

Uniform mechanism question is now quantitative, not existential:
what density of each `2/3 mod 8` class do subclass words cover as
depth grows, and is there a word family with excursion `E2 → −∞`
covering a positive-density subclass, or does coverage stay thin?
Cheapest decisive probe: ball BFS recording the union of validity
balls at depth ≤ 40 per class (exact rational density), plus a word
for the specific subclass containing `j = 17587` (`179 mod 512`,
refine as needed) if one exists at moderate depth — that would flip
the matching label at the gate-free instance. Telescope says any
such word still nets `(9, −4)`; only the excursion can grow.
