# Exact compensation threshold for delayed one-halving exits

This extends the written construction in [PR #38 at 9ea43ea](https://github.com/Svyable/collatz/blob/9ea43ea5ecdede5bdb665bcb83d99b52464377bd/research/ONE-HALVING-DELAYED.md). It optimizes the two-block route, not arbitrary Collatz trajectories. The full one-halving case remains open.

## Exact threshold, including the negative side

Use the same \(r\ge2,\ a\ge1,\ K\ge1,\ J\ge1\), with \(3^{r-1}u=4^a w+1\), \(n=2^r u-1\), and \(y=2\cdot3^a w+1\). Then
\[
 y=R n+B,\quad R=\frac{3^{a+r-1}}{2^{2a+r-1}},\qquad B=1+(3/4)^a((3/2)^{r-1}-2)>0.
\]
Every legal word containing \(K\) copies of \(G\) and \(J\) copies of \(H\) has the same total multiplier from \(n\),
\[
 \Lambda=\frac{3^{a+r-1+2(K+J)}}{2^{2a+r-1+3K+4J}},
\]
and its intercept is positive. Thus **if \(\Lambda\ge1\), no start in this slice descends below its origin at this endpoint**, in any order of the blocks. If \(\Lambda<1\), all sufficiently large members of any legal progression descend at the endpoint. More explicitly for an endpoint \(\Lambda n+b\), the exact exceptional interval is \(n\le b/(1-\Lambda)\). The threshold \(J_\min\) in the sorted \(G^KH^J\) route is the least \(J\ge1\) satisfying the integer comparison
\[
 3^{a+r-1+2(K+J)}<2^{2a+r-1+3K+4J}.
\]
For fixed \(r,a\) this is \(\log(9/8)/\log(16/9)\cdot K+O_{r,a}(1)\). At \(r=2,a=1,K=1000\), exactly 205 contracting blocks suffice on a tail, versus 1002 in the coarse compensation bound. This count is for the prescribed \(G^KH^J\) route; it does not preclude other smaller-orbit certificates.

**Order rule.** \(H(G(x))=(81x+85)/128\), whereas \(G(H(x))=(81x+125)/128\). Swapping an earlier \(H\) and later adjacent \(G\) lowers the final affine intercept by \(5/16\) times the multiplier of the remaining suffix. Since all multipliers are positive, \(G^KH^J\) minimizes the extrapolated endpoint at fixed counts. Sorting is an affine comparison, not a claim that two orders are legal on the same input.

## Legality for the exact shortest suffix

The CRT proof of PR #38 only needs \(J\ge1\), not \(J=r+K\). Put \(M=8^K16^J\). Choose \(c\) modulo \(M\) with \(7\cdot9^K c\equiv40\cdot8^K\bmod M\). Then \(c=8^K d\), where \(d\equiv8\bmod16\). Set \(w\equiv ((c-6)/2)\,3^{-a}\bmod M/2\) and \(4^a w\equiv-1\bmod3^{r-1}\). Coprimality gives an infinite CRT progression of positive \(w\), and the first congruence makes \(w\) odd. During the first \(K\) blocks,
\[
 y_j+5=9^j8^{K-j}d,
\]
so for \(j<K\) each \(y_j\equiv59\bmod64\): its climb is two, its halving count is one, and its twin valuation is exactly two. These are genuine recursive exits. At \(j=K\), \(7y_K\equiv5\bmod16^J\). Since \(7H(x)-5=(9/16)(7x-5)\), all \(J\) prescribed contracting blocks are legal. Take a sufficiently large member to absorb the finite affine offset. This proves sharpness of the eventual block count on these legal families.

## Checked progression and research boundary

At \(r=2,a=1,K=1\), one contracting block is enough: \(w=95+192q\) gives \(n=507+1024q\), then \(571+1152q\), then \(643+1296q\), then \(362+729q<n\). The three checkpoint identities and strict final inequality are kernel-checked for every \(q\ge0\), not merely sampled. The Lean file also certifies the affine slope/offset comparison, using standard axioms only.

The general CRT/sorting statements are written proofs. The exact Python replay checks both sides of the threshold and spot-checks sorting. The outside cases are (1) legal runs that never accumulate enough contraction to offset the original scale and (2) runs that leave this two-block language. Nothing here excludes either for a hypothetical counterexample. The next move is to construct returns from outside the language, not to add more contracting blocks to progressions that already work. No priority claim.
