# Leapfrog: exact meeting census and signed obstruction

Base: main at 0f17a46acd128ced089d7c50206d3d81b060afb1 (merged PR #11).
Status: mathematical derivation and exact Python replay; not Lean-certified.
No claim of Residual11 shrink, upstream reduction certification, or Collatz solution.

## Statement pin

Use the shortcut map T(n)=n/2 for even n and (3n+1)/2 for odd n,
extended to all integers. Put b(j)=3178+4608j and c(j)=9b(j)-1.
For every D>=0 and every nonnegative j with j=-1 mod 2^(D+7),
there are no a,c<=D such that T^a(b(j))=T^c(c(j)).
In particular no uniform finite depth or finite collection of bounded-depth
direct-meeting identities covers the entire j-family. This does NOT assert
an obstruction to eventual meeting or coverage of a restricted sparse domain.

## Proof

At j=-1 the starts are -1430 and -12871. Exact signed orbit lists
until the first repeat are:
- left: -1430,-715,-1072,-536,-268,-134,-67,-100,-50,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34,-17; next -25.
- right: -12871,-19306,-9653,-14479,-21718,-10859,-16288,-8144,-4072,-2036,-1018,-509,-763,-1144,-572,-286,-143,-214,-107,-160,-80,-40,-20,-10,-5,-7; next -10.

These sets are disjoint and lie in (-65536,0), so their residues modulo
65536 are disjoint. If x=y mod 2^s with s>=1, x and y have equal parity;
T(x)=T(y) mod 2^(s-1), since their difference is divided by 2 or
multiplied by 3 and divided by 2. Iterate this fact.
Both initial differences from the respective signed starts are multiples
of 4608(j+1), and 4608=9*2^9. Thus on the specified cylinder they are
divisible by 2^(D+16). Every iterate through depth D is congruent to its
signed anchor modulo 2^16. Disjoint signed residues exclude every cross-depth
meeting. Positive starts make this a statement about ordinary Collatz.
QED (paper proof, not kernel certification).

## Reusable census

For a fixed parity word of length a with p odd steps, the affine slope
is multiplied by 3^p/2^a. Consequently an infinite affine-ray identity
between the two endpoints at lengths a,c requires
3^p/2^a=9*3^q/2^c; unique prime factorization implies a=c and p=q+2.
Thus synchronized search is complete for infinite affine-ray identities
of bounded depth. It does not enumerate isolated asynchronous meetings.

The search maintains exact pairs of affine forms and splits a cylinder
only if a coefficient is odd (next parity depends on its parameter).
On a split j=r+m*u, substitute u=bit+2*v. Otherwise parity is fixed
and one exact affine step is possible. Stop a ray on coefficient and
constant equality; later synchronized meetings on that ray are redundant.
The leaf partition is exhaustive by induction on the search depth.

Reproduce:
    python3 scripts/collatz_leapfrog.py --self-test --depth 22
    python3 scripts/collatz_leapfrog.py --depth 26

Local replay: self-test passed. D=22: 12 disjoint first-meeting rays,
21/8192 residues (matches PR #11). D=26: 357 rays, 1029/131072 residues;
first-depth counts {20:2,21:3,22:7,23:19,24:42,25:89,26:195}.
The D=26 results are exact arithmetic, not Lean certificates.

## Next proof gates

1. Formalize the signed congruence lifting and finite trace replay in Lean.
2. Decide whether the actual upstream Residual11 domain intersects these
   obstruction cylinders at unbounded depth; the full-family obstruction
   alone does not answer this.
3. Replace fixed-depth ray enumeration with a genuinely unbounded
   termination argument or a different rank-decreasing transfer, with
   the necessary domain and reduction certified independently.
