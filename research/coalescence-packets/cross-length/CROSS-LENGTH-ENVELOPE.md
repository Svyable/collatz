# Collatz inverse envelopes without a clock cutoff

Use the shortcut Collatz map \(T(n)=n/2\) for even \(n\), and \(T(n)=(3n+1)/2\) for odd \(n\). For endpoint \(y>0\), define \(I_t(y)\) as the smallest positive starting value whose orbit reaches \(y\) on a prefix with exactly \(t\) odd steps. Leave it undefined if none exists. The odd-step count is fixed but the total length is not. Inverse-tree encodings are classical (see [Applegate–Lagarias](https://websites.umich.edu/lagarias/doc/3x%2B1bound.pdf)); no priority claim is made for the bounds or the cylinder below.

## Finite exact search, not a clock guess

The reverse moves are \(E(z)=2z\) and \(O(z)=(2z-1)/3\), with \(O\) allowed only for \(z\equiv2\pmod3\). The minimum has no final doubling: remove it to obtain a smaller positive antecedent with the same odd budget. Before each inverse odd step, suppose \(r\ge1\) odds remain and there are \(a\) doublings. In an optimal path,
\[
                         a<2\cdot 3^{r-1}.
\]
Indeed Euler's theorem gives \(2^{2\cdot3^{r-1}}\equiv1\bmod 3^r\). If \(a\) is at least this period, remove one period. The new value entering the first odd inverse is smaller and congruent to the old value modulo \(3^r\). Subsequent doublings preserve congruence; an odd inverse preserves integrality and divides the guaranteed congruence modulus by three. Thus the entire remaining word is still legal. Every intermediate value is positive, because a positive integer allowing an odd inverse is at least two. Strict inequality propagates through the increasing maps. This contradicts minimality. Therefore the exact recursion uses the finite range \(0\le a<2\cdot3^{t-1}\) for the leading block and recurses at budget \(t-1\) on \(O(2^a y)\); \(I_0(y)=y\). Empty branches are ignored. This makes no assertion of polynomial running time, a uniformly bounded odd budget, or general Collatz termination.

## A uniform obstruction around all-odd prefixes

In shifted coordinates \(u=z+1\), the reverse moves are \(u\mapsto2u-1\) and \(u\mapsto2u/3\). A path with \(t\) odd inverse steps from \(y\) to \(x\) satisfies \(x+1\ge(2/3)^t(y+1)\). If at least one even inverse occurs, then \(x+2\ge 2(2/3)^t(y+1)\): at the last even inverse \(x_{\rm mid}+2=2(z+1)\); subsequent odd inverses give \(x'+2\ge(2/3)(x+2)\).

If the forward prefix from \(n>1\) to \(y\) is all odd of length \(r\), then \(y+1=(3/2)^r(n+1)\). It follows that:
* At most \(r\) odd inverses can never produce a smaller companion, however many doublings are allowed.
* With \(r+1\) odd inverses and at least one doubling, the second bound gives \(x+2\ge4(n+1)/3\), hence \(x\ge n\).
* With \(r+1\) odd inverses and no doubling, the first \(r\) steps retrace to \(n\). A smaller companion exists exactly when \(n\equiv2\bmod3\), by one ordinary odd inverse of \(n\).

## A concrete unequal-clock cylinder

For every \(q\ge0\),
\[
 T^4(5695+11664q)=28835+59049q=T^{13}(3999+8192q).
\]
The four steps on the larger start are all odd, and the meeting point lies above it. The smaller start is positive and strictly smaller throughout the cylinder. The inverse word from the meeting point is \(\mathrm{OOOEEOOEOOOOO}\); its first detour is before reaching the larger start. The chosen cylinder has \(n\equiv7\bmod9\), so it is outside both the immediate odd-predecessor case and the inverse \(8/9\) construction using \(n\equiv4\bmod9\). This is an exact family, not a coverage estimate. No overlap with Principia's residual is asserted.

## Verification boundary

Lean 4.35.0-rc2 checks the two scaled inequalities, the one-surplus obstruction with a doubling, and the entire unequal-clock cylinder. Transitive axioms reported by the checked declarations: propext and Quot.sound. The Euler-period compression and the remaining deductions above are written proofs. The exact replay compares capped minima against longer finite searches and tests the cylinder; these finite tests are not evidence of completeness on their own. No full proof or registry claim.

The next target is not another height cutoff: find a transport inequality that bounds the needed *surplus odd count* on a specific live residual, or construct explicit classes that require growing surplus.
