# Affine Coalescence Geometry: a persistent mixed profinite obstruction

Status: written all-clock argument, arithmetic-core Lean candidates pending CI.
No Collatz proof, no novelty claim, no independently checked full chart/topology Lean adapter.
Inspired by the user's Affine Coalescence Geometry formulation, not a claim about Alpöge's work.

## Exact theorem to certify

For L >= 1, let H_L = { n > 0 : n = -1 mod 2^L, n = 0 mod 3^L }.
For every n in H_L, every 0 < m < n and all a,b <= L, T^a(n) != T^b(m).
Here T is the positive-integer shortcut map. This is stronger than obstruction
to a fixed-parity contracting chart. It is a statement about all bounded
ordinary meetings, including asynchronous ones. H_L is one residue class
modulo 6^L by CRT, hence cofinal with exact natural density 6^-L.
H_L is nested; its intersection as clopen cylinders in Z_2 x Z_3 is the
mixed point (-1,0). It is not a positive integer counterexample.

## Written proof

1. For a <= L, the first a branches on n are odd, since n+1 is divisible
   by 2^L. Thus T^a(n) = A*n + A-1 where A=3^a/2^a.
   The target's actual b-step parity word has affine map F(m)=M*m+c,
   M=3^v/2^b with 0<=v<=b, and 0<=c<=(3/2)^b-1. The offset bound follows
   by induction using that the even branch divides by two and the odd
   branch maps c to (3c+1)/2.
2. Suppose a meeting exists with m<n. If A>M, their difference is at
   least 2^-L because both slopes have denominators dividing 2^L.
   Since n>=3^L, (A-M)*n >= (3/2)^L > c. Consequently
   A*n+A-1 >= A*n > M*n+c >= M*m+c, a contradiction.
   Therefore M>=A>0, and b>=a (the maximal b-step slope is (3/2)^b).
3. Reverse the target's actual word from its endpoint, but instead
   start at z_0=A-1 (the source's affine extension evaluated at zero).
   The reverse branches are E(z)=2z and O(z)=(2z-1)/3. For j=0..b,
   write v_j for the number of reverse odd branches so far. If p_j is
   the actual integer at distance j back from the common endpoint,
   then z_j=p_j - 2^j*A*n/3^v_j. This follows by affine subtraction
   at every reverse step. For j>=a the subtracted quantity is an
   integer: it is 2^(j-a)*3^a*n/3^v_j, and n is divisible by 3^L
   with v_j<=L. Hence z_j is an integer for all j>=a.
4. For 0<=j<=a use the reference r_j=(3/2)^(a-j)-1.
   It is nonnegative, r_0=z_0, r_a=0, and r_(j+1)=O(r_j).
   Both E and O are increasing; for x>=0, E(x)>O(x).
   Inductively z_j>=r_j. Any even branch before a forces a strict
   inequality which propagates to step a. Hence z_a>=0.
5. For j>=a, the z_j are integers. A valid even inverse preserves
   nonnegativity and positivity. A valid odd inverse also does:
   if z is an integer >=1, (2z-1)/3>0, and if z=0 the result -1/3
   is not an integer. Thus all z_j for j>=a are nonnegative integers;
   if any is positive, every subsequent one is positive.
6. The final shadow z_b satisfies M*z_b+c=A-1. With M>=A and c>=0,
   z_b<1. Therefore z_b=0. By steps 4-5, z_a=0, the first a reverse
   branches must all be odd, and every remaining branch must be even.
   In particular v=a, so M=3^a/2^b. Combined with M>=A, this forces
   b=a and M=A. Finally z_b=m-(A/M)*n=0 forces m=n, contradiction.

The case a=0 is included: the reference has zero length and starts at 0.
The proof does not assume anything about eventual positive orbits.
The proof also avoids defining Collatz on the full profinite product;
it works directly on finite arithmetic cylinders.

## Consequences for the atlas

For each L, the depth-L atlas misses H_L, so its asymptotic density
is at most 1-6^-L. In the language of finite clopen chart domains,
the mixed point (-1,0) lies outside every finite-clock atlas.
For an eventual chart whose base excludes small n, choose arbitrarily
large representatives in the relevant CRT cylinder: every valid
contracting chart produces a genuinely smaller positive m, contradicting
the theorem. This conclusion assumes the chart's cylinder is its actual
asymptotic arithmetic domain in Z_2 x Z_3 (the ordinary parity-fiber
moduli are 2^d3^e). For arbitrary moduli use the full congruence including
the other prime factors, or restrict to the stated parity-fiber atlas.
Compactness is therefore not an escape via a full finite ordinary atlas.

Do not conclude that the obstruction locus is a singleton, that it has
positive limiting measure, or that Collatz fails. A fixed positive integer
cannot lie in every H_L. A non-uniform finite-clock proof or an enlarged
certificate calculus is not ruled out.

## Next structural target

Replace the ordinary chart atlas by a ranked correspondence atlas:
ordinary meetings are edges of weight zero; a certified comparison
edge is available only below the current wallet rank. Investigate
whether the mixed cylinder survives under these extra edges on actual
Principia request rays. Do not import the ordinary obstruction as an
obstruction to rank-paid paths. Compare PR #19's cofinal sparse shadows
and PR #20's multi-gate closure, and #25/#30's rank calculus.
A useful next lemma is a dichotomy: either a request ray eventually leaves
the mixed cylinders at an explicit clock depending on source, or it admits
a paid comparison that bypasses that cylinder. Neither clause is proved here.

## Formalization boundary

Collatz/MixedProfiniteObstruction.lean proves candidates for the rational
inverse rigidity core (steps 4-6), using an explicit integral-tail premise.
The chart-to-trace construction, coefficient denominator bound, CRT lemma
and full finite-clock theorem still require a Lean adapter. No unproved
result is imported as an axiom.
Run python3 scripts/mixed_profinite_obstruction.py for exact finite regressions.
Run lake env lean --wfail Collatz/MixedProfiniteObstruction.lean for core
replay. The dedicated workflow audits named theorems against standard axioms.
