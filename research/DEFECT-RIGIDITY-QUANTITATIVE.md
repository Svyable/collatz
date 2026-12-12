# Quantitative defect rigidity: inverse rotation shadowing and harmonic birth budget

2026-12-10. Follow-up to [DEFECT-GEOMETRY.md](DEFECT-GEOMETRY.md), inspected at d6d386fd90722d267a6aad5d9ee2c367e3029e24 (PR #26). Written elementary proof plus executed exact Python arithmetic replay. NOT Lean-certified, not a novelty claim, not a Collatz solution. The certified engine and release artifacts are untouched.

## 1. Exact target and definitions

Keep the shortcut map T and an invariant binary label p on positive integers, p(T(n))=p(n). The termination indicator is one such label. Normalize a positive integer x to its logarithmic dyadic-circle coordinate log2(x) mod 1. The grid at level k consists of coordinates of integers 2^k <= n <= 2^(k+1); endpoints 0 and 1 are identified. Labels on all coarser grid points persist by p(2n)=p(n).

Let d(n)=p(n) XOR p(n+1). Define V_k(J) as the number of nonzero grid edges wholly contained in an open arc J of the circle (for the whole circle, write V_k). Length |J| is in logarithmic coordinates, with circumference 1. Subdivision preserves at least one nonzero child of every nonzero parent, so V_k(J) is nondecreasing. An arc that crosses the coordinate seam uses the same circular grid, with the seam endpoints identified. This count is over ordinary integers, not F2.

**Theorem (quantitative rigidity).** For any nonconstant invariant p and every nonempty open arc J,

    limsup_{k -> infinity} V_k(J)/k >= |J|/14.

In particular, V_k(J)=o(k) on even one open arc forces p constant. Applied to the termination indicator, this sufficient condition is also necessary for Collatz. More precisely, a bound V_k(J) <= c*k eventually, with c < |J|/14, suffices. The result concerns limsup, not liminf; no bounded-type assumption about log2(3) is made.

This is a stronger reduction than bounded variation, but the sublinear upper bound is NOT proved here.

## 2. The new lemma: inverse rotation shadowing at linear cost

Set alpha=log2(3). Given any positive integer m, normalize within its orbit-equivalence class to a seed n coprime to 3: strip powers of 2; if the resulting odd m0 is divisible by 3, apply T once. Thus n>0 and 3 does not divide n, with p(n)=p(m).

For any y>0 coprime to 3 and E>=2, one can choose e in {E,E+1,E+2,E+3} such that 2^e*y mod 9 is 4 or 7. Indeed the powers of 2 mod 9 run through 1,2,4,8,7,5; the target exponents have cyclic gaps 2 and 4, and multiplication by a unit rotates that cycle. Define x=(2^e*y-1)/3. Then x is positive odd and coprime to 3 (x mod 3 is 1 or 2). The exact legal shortcut path is T(x)=2^(e-1)*y followed by e-1 even steps, hence T^e(x)=y. In particular p(x)=p(y).

For given precision E, choose only the FIRST inverse exponent e_1 in [E,E+3]. On every subsequent inverse step choose e_i in [2,5]. Write x_0=n, K_i=e_1+...+e_i. Iteration of the inverse formula gives

    x_a / 2^K_a = n/3^a - sum_{i=1}^a 1/(3^(a-i+1) * 2^K_i).

Thus x_a/2^K_a=(n/3^a)*(1-delta_a) with

    0 < delta_a = (1/n) sum_{i=1}^a 3^(i-1)/2^K_i
                < 4/(n*2^E),

because K_i>=E+2(i-1) and sum_{i>=0}(3/4)^i=4. The first large exponent controls the *relative* error for arbitrarily many later inverse steps. This eliminates the quadratic cost of selecting every exponent large. All x_a have label p(n).

Also K_a<=E+3+5(a-1). Since x_a < 2^K_a*n/3^a and alpha>3/2 (3^2>2^3), its grid level floor(log2 x_a) is at most E+3+ceil(7a/2)+bit_length(n). The a=0 point n needs only bit_length(n)-1. The exact arithmetic replay below verifies the relative and height inequalities.

## 3. Rational rotation nets, then quantitative rigidity

The irrationality of alpha follows from unique prime factorization. By the elementary Dirichlet approximation theorem (pigeonhole on fractional parts of j*alpha and reduce the fraction), there are infinitely many coprime P,q with q unbounded and |alpha-P/q|<1/q^2. For completeness, the pigeonhole construction with N+1 fractional parts gives integers 1<=s<=N and r with |s*alpha-r|<1/N. The reduced fractions satisfy the desired bound, and their denominators cannot remain bounded as N grows because alpha is irrational.

For such a q>=5, take E=ceil(log2(32q)). Then delta_a<1/(8q), so |-log2(1-delta_a)| <= 4*delta_a < 1/(2q); this uses ln(2)>=1/2 and delta_a<=1/2. For a=0 there is no error. Therefore the circular distance from log2(x_a) to log2(n)-a*alpha is <1/(2q).

The q points log2(n)-a*P/q mod 1, 0<=a<q, are an exact equally spaced net. The distance from any point of the circle to some net point is <=1/(2q). For that index a, replacement of P/q by alpha adds <1/q; inverse shadowing adds <1/(2q). Hence every point of the circle lies at circular distance <2/q from a normalized integer of the specified orbit class.

Now suppose p nonconstant and fix two seeds n0,n1 with opposite labels, made coprime to 3 as above. Define L=max(bit_length(n0),bit_length(n1)) and

    H_q = ceil(log2(32q)) + 3 + ceil(7q/2) + L.

All the shadowing points for both seeds, 0<=a<q, belong to grid H_q by doubling. Every open arc of length 4/q therefore contains points of BOTH labels on that grid. For an arc J of length l>0, partition its initial length 4*floor(l*q/4)/q into floor(l*q/4) open subarcs of length 4/q. Their interiors are disjoint. Each contains points of both labels and hence at least one wholly contained nonzero edge. This proves the explicit finite-resolution inequality

    V_(H_q)(J) >= floor(l*q/4).

The same conclusion persists at every finer grid. Divide by H_q, use H_q/q -> 7/2 along the unbounded approximating denominators, and take limsup. This gives l/14. For p constant, all variation is zero, proving the claimed equivalence with sublinear variation for the termination label.

The same argument gives an explicit bound on monochromatic gaps at H_q: no open arc of length 4/q can be monochromatic on its grid. It does not assert uniform linear growth at every k: successive good denominators can be far apart. No numerical approximation of alpha is needed for the theorem.

## 4. Defect birth and an exact energy reduction

Define the binary defect birth indicator

    beta(n) = 1 if p(n)=p(n+1) != p(3n+2), and 0 otherwise,
    Z_k = sum_{2^k <= n < 2^(k+1)} beta(n).

This uses p(2n)=p(n), p(2n+2)=p(n+1), p(2n+1)=p(3n+2). A parent edge with opposite labels produces exactly one nonzero child. An equal-label parent produces either zero or two nonzero children; the latter occurs exactly when beta(n)=1. Thus, as ordinary integer equalities,

    V_(k+1) = V_k + 2*Z_k,
    V_k = 2*sum_{0<=j<k} Z_j,  since V_0=0.

No cancellations are hidden by working modulo 2. Define harmonic birth energy

    B(p) = sum_{k>=0} Z_k/(k+1) in [0,+infinity].

For any nonconstant invariant p this energy diverges. Proof: by the theorem on the whole circle, infinitely many positive k satisfy V_k >= k/28. Choose a subsequence with pairwise disjoint integer blocks [k,2k]. Monotonicity implies

    sum_{k<=j<=2k} V_j/j^2 >= 1/112

on each block. Therefore sum_{j>=1} V_j/j^2 diverges. Nonnegative summation and the exact birth identity give

    sum_{j>=1} V_j/j^2 = 2*sum_{k>=0} Z_k * sum_{j>=k+1} 1/j^2.

For a=k+1>=1, the inner sum lies between 1/a and 2/a by integral comparison. Consequently finite harmonic birth energy is equivalent to finite weighted variation energy, and implies p constant.

In particular, for the termination indicator, full Collatz is equivalent to

    sum_{n>=1, p(n)=p(n+1)!=p(3n+2)}
        1/(1+floor(log2 n)) < infinity.

This is a quantitative, one-sided target on a nonnegative birth budget; no probability, independence, density-one assumption or measurable extension is required. A stronger sufficient condition is Z_k=0 eventually; a bound on the cumulative births sublinear in k also suffices by the previous theorem. None of these upper bounds is established. Density zero of the nonterminating integers alone would not establish sublinear variation or finite birth energy.

## 5. Attack queue and limits

The new target is a summable upper estimate on the birth events beta(n), using the coupled binary/ternary laws and the previously derived affine gate identity Q(k)=E(z) XOR E(C(z)) XOR L_30(A^2(z)). It is not legitimate to bound that translation defect by zero without a certificate or a valid lower-rank comparison. A finite check of many zeros is also not an upper bound on the infinite budget. The alternative target is to exclude the linear lower bound in one fixed logarithmic arc; even a limsup coefficient strictly less than |J|/14 there suffices.

This does not prove a global birth estimate, close the PP-0008 bridge or Principia's profile, or settle Collatz. The proof uses standard elementary Diophantine approximation and an explicit inverse-chain estimate. Historical novelty was not checked. No independent review or Lean certification. Next formalization: bounded-exponent inverse lemma and exact height/error estimates; rational net lemma; variation lower bound; birth identity and harmonic comparison. The root AGENTS.md was inaccessible in the prior turn, so this continuation follows the repository's PR-only research isolation and the user's spec-first standard.

## 6. Reproduction (Python 3, standard library only)

The replay checks the rational approximants by exact power comparison, the inverse paths and error/height inequalities for six actual positive roots (not hypothetical opposite-label examples), and every binary midpoint refinement of a four-edge cycle. It is not a finite verification of the theorem about nonconstant invariant labels.

```python
from math import gcd
from itertools import product

def T(n): return (3*n+1)//2 if n&1 else n//2

def it(n,e):
    for _ in range(e): n=T(n)
    return n

def seed(m):
    while m%2==0: m//=2
    if m%3==0: m=T(m)
    return m

def inverse(y,E):
    e=next(e for e in range(E,E+4) if pow(2,e,9)*y%9 in (4,7))
    x=((1<<e)*y-1)//3
    assert x>0 and x%2==1 and x%3!=0 and it(x,e)==y
    return x,e

roots=(1,5,7,19,27,1234567)
checks=0
for p,q in [(11,7),(84,53),(1054,665)]:
    assert gcd(p,q)==1 and 2**(p*q-1)<3**(q*q)<2**(p*q+1)
    assert len({(p*a)%q for a in range(q)})==q
    E=(32*q-1).bit_length()
    H=E+3+(7*q+1)//2+max(seed(m).bit_length() for m in roots)
    for m in roots:
        n=seed(m); x=n; K=0; P=1
        assert n%3!=0
        for a in range(1,q):
            x,e=inverse(x,E if a==1 else 2)
            K+=e; P*=3
            diff=(n<<K)-P*x
            assert 0<diff and (diff<<E)<4*(n<<K)
            assert 8*q*diff<=n<<K
            assert x.bit_length()-1<=H
            checks+=1
    print('q',q,'H',H)
birth=0
for a in product(range(2),repeat=4):
    for b in product(range(2),repeat=4):
        v=sum(a[i]!=a[(i+1)%4] for i in range(4))
        vv=sum((a[i]!=b[i])+(b[i]!=a[(i+1)%4]) for i in range(4))
        z=sum(a[i]==a[(i+1)%4] and b[i]!=a[i] for i in range(4))
        assert vv==v+2*z
        birth+=1
print('inverse steps',checks,'birth patterns',birth)
```

Executed in the current local Python environment, exact output:

    q 7 H 57
    q 53 H 221
    q 665 H 2367
    inverse steps 4332 birth patterns 256

Lean and lake were checked and not installed in the local runtime. No kernel build or axiom audit for this note.
