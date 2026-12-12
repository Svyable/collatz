# Fixed-input fresh-branch minimization

For a fixed positive one-halving input n=2^r u−1 with r≥2, u odd, and
3^r u≡3 mod 4, put h=(3^r u−1)/2 and p=T(h). The forward arm reaches p
in r+2 shortcut steps. Search backward from p via E^{2k}O with k≥1,
then allow exactly t more odd inverses and arbitrarily many doublings.
Seek the smallest positive endpoint m<n. E(x)=2x; O(x)=(2x−1)/3 is legal
at x≡2 mod 3. The fresh seeds, with k=0 excluded, are
q_k=4^kh+(4^k−1)/3. Trailing doublings may be omitted in an endpoint
minimization, since they only increase the endpoint without changing t.

## Two exact pruning rules

1. **Size.** With s odd inverses still to spend, a winning state x obeys
   2^s(x+1) ≤ 3^s n. Every odd inverse multiplies the shifted coordinate
   by 2/3; doublings increase it. Since the endpoint is <n, its shifted
   coordinate is at most n. This bounds k and the length of each next
   doubling run, without imposing any clock cutoff.
2. **Residue.** At equal s, if x≤y and x≡y mod 3^s, x dominates y.
   A legal continuation at y with exactly s odd inverses is legal at x:
   a doubling preserves congruence and an odd inverse consumes one
   factor of 3. Both operations preserve order, and legal odd inverses
   of positive integers stay positive. The bound in rule 1 holds at x
   whenever it holds at y. So retain only the smallest reachable state
   per residue. Induction on s shows this preserves the exact minimum,
   not just some successful witness.

The resulting search is complete for **fixed n and t** in this fresh
branch, even with no limit on k or on the number of even steps. It does
not bound t and does not test meetings on other forward vertices.

## Exact run

Of the 625 eligible odd starts below 5001, 86 have a smaller fresh-branch
source with t≤10; 68 succeed with all optional doublings before the
first of those t odd inverses, and 18 more need doublings later at this
budget. The other 539 are only exclusions for this branch and this
odd-inverse budget. 121 queries were cross-checked against an unmerged
state search. Every returned witness was replayed in the forward map.

The first stratified witness is n=239 and m=167; both hit 911 in 6 and
15 shortcut steps respectively. After reaching the first fresh seed,
the doubling counts before the ten odd inverses are
(0,0,0,0,0,1,0,1,0,0). No one-run completion wins at n=239 for t≤10,
even allowing unbounded doubling lengths. The positive witness itself
extends symbolically to

    T^6(239 + 46656q) = T^15(167 + 32768q) = 911 + 177147q, q≥0.

This progression claim follows by propagating the two affine forms
with exact parity. The absence of one-run wins is for n=239 only, not
claimed for the whole progression. This is not a Collatz proof or a
claim of overlap with a pinned residual.

Replay with `node research/fresh-branch-inverse/fixed-input-search.mjs`.
The separate Lean module checks only the affine meeting and smaller
positive start, not the general pruning theorem or census.

Local replay: Lean 4.35.0-rc2 with warnings as errors returned exit 0;
`CollatzFreshBranch.fixed_input_detour` uses only `propext` and
`Quot.sound`. The Node replay returned exit 0 with the counts above.
