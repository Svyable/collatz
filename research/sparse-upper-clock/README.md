# No uniform forward-payment clock on the pinned sparse Profile214 set

**Status:** general orbit arithmetic kernel-checked; membership in the
pinned sparse set follows by the written source bridge below. No claim
about all of Residual11, variable-depth payment, or Collatz termination.

## Exact family and clocks

Let e=34+162q with q≥0. Then

    n=2^e−1=507903+497664t,
    B=10+144(1045+1024t)=(2^(e+3)−2)/27.

The parameter t is a nonnegative integer: the initial t is 34520 and
2^162 ≡1 (mod 243); the factor 2^11 is already present. The two
ordinary shortcut iterates of the upper arm satisfy

    T²(9B−1)=2n+1=2^(e+1)−1.

At shortcut clocks 0 and 1 the upper arm is already above B. A Mersenne
start 2^h−1 ascends through all first h shortcut iterates, by the formula
T^j(2^h−1)=3^j 2^(h−j)−1 for j≤h. Hence every upper-arm iterate through
clock e+3 stays above B, and in particular cannot hit the paid interval
196609·x≤B.

## Why these parents really are sparse

Use the immutable Principia sync
[11eed2df](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/11eed2df36508618af4ec2a3df933af752e8d6d2).
The exact packed table in TriplingMersenneSupport has zero-based row
12172 (source base, source stride, parent index base, parent index stride)
equal to (507903,497664,1045,1024). This is exactly the displayed ray.
The binary length of n=2^e−1 is e, so the explicit Mersenne ascent proves
there is no positive smaller iterate at any clock inspected by the
Nat.size pruning. Thus TriplingOneFamilySparseRequests.sparse_of_request
applies and B lies in S. The table identity is checked by SHA-1 of the
pinned Git blob and SHA-256 of all 18,822 decoded tuples. The external
Lean adapter for that table and for sparse_of_request is not built here.
The standalone Lean file formalizes the request parameter existence,
all source inequalities, and all upper-arm inequalities. It is not
a proof of membership in Residual11, which imposes additional tests.

## Which rays can witness deeper cylinders?

For v₂(243j+17)≥23 (i.e. at least 25 binary digits in the first odd upper
endpoint plus one), the replay isolates exactly three possible witness
rows after source pruning: 0, 12172 and 13203, including the family above.
The same three upper-bound the possible witness rows at every higher
threshold, by containment.

For the raw ray j=k+d t, solvability at any sufficiently high precision
is exactly v₂(243k+17)≥v₂(243d). It holds on 371 rays. At depth 25,
the replay treats each compatible parameter t as a single dyadic
progression. The other 368 rays have a source word of length ≤35
with contracting slope, with its parity fixed throughout that progression.
The smallest source of each progression already drops under its word,
and has enough binary-length clock to see that drop. A negative affine
difference at the smallest source with slope <1 stays negative for
every later source in that progression. These are finite arithmetic
certificates of uniform pruning at the stated depth, not a density
estimate. The three surviving ray numbers are *possible witnesses*,
not certificates for every member of their ray. The displayed infinite
family is witnessed by each of the three.

## Reproducibility

Lean 4.35.0-rc2, warnings as errors; four declarations have only
propext and Quot.sound. For arithmetic use Node and the upstream file:

    lean -DwarningAsError=true SparseUpper.lean
    node replay.mjs /path/to/pinned/TriplingMersenneSupport.lean

The replay checked all 18,822 rows and ran 44,460 exact trajectory
checks on twelve exponents. The all-exponent orbit theorem is not inferred
from those finite checks. Next: determine whether Residual11 has
unbounded intersection with these upper-arm cylinders or already pays
them by a non-forward bridge. Either answer changes the proof search.
