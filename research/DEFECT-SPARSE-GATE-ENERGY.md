# Sparse-gate energy: compress defect births onto the PP-0008 bridge progression

2026-12-10. Independent continuation of PR #26, pinned predecessor e6b9d6938c04b57b996ef14f9fa484cb96e96942. Uses the written quantitative rigidity and harmonic birth divergence theorem in [DEFECT-RIGIDITY-QUANTITATIVE.md](DEFECT-RIGIDITY-QUANTITATIVE.md), and the arithmetic of [DEFECT-GEOMETRY.md](DEFECT-GEOMETRY.md). No external Principia reduction is assumed. Written proof and executed finite arithmetic replay; NOT Lean-certified, a priority claim, or a Collatz solution. No changes to the certified engine or published releases.

## 1. Exact specification and result

Let T be the shortcut Collatz map. Let p be any invariant binary label on positive integers, so p(T(n))=p(n). Use XOR for label differences, and regard a resulting bit as an ordinary integer when counting or weighting. Put

    d(n) = p(n) XOR p(n+1),
    F(n) = p(n) XOR p(2n+1) = d(2n),
    E(z) = p(z) XOR p(6z+1),
    beta(n) = F(n)*(1-d(n)),
    ell(n) = 1 + floor(log2 n).

Here beta is exactly the midpoint birth indicator from the preceding note, and B(p)=sum_{n>=1} beta(n)/ell(n) is its harmonic birth energy. For z>=2, z=2 mod 3, define

    R(z) = v3(4z+1),
    mstar(z) = 2^R(z)*(4z+1)/3^R(z) - 1,
    J(z) = v3(mstar(z)),
    W(z) = (1+v2(z)+R(z)+J(z))/ell(z),
    G(p) = sum_{z>=2, z=2 mod 3} W(z)*E(z).

All terms in B and G are nonnegative real numbers; extended-infinite sums are allowed. The new theorem is

    B(p) <= 16*G(p).

By the predecessor's proved-in-prose implication B(p)<infinity => p constant, this yields the stronger sparse-gate criterion

    G(p)<infinity => p constant.

For the termination indicator this is equivalent to unrestricted Collatz (the converse is immediate since a constant label gives zero energy). For all invariant labels, the theorem also implies that if all but finitely many of the PP-0008 gates z~6z+1, z=2 mod 3, are orbit meetings, then full Collatz follows. It allows some infinite sets of exceptional gates as well. It does not establish any upper bound on G for the actual termination indicator.

## 2. Exact midpoint transport and the finite inverse fibre

For odd n, T(2n+1)=3n+2=2*T(n)+1. Invariance therefore gives F(n)=F(T(n)). For m odd positive, p(4m+1)=p(m), because T(4m+1)=4*T(m), so F(2m)=0. For arbitrary positive z, T(8z+1)=2*(6z+1), so F(4z)=E(z).

Every positive odd n has a finite initial odd run of length r=v2(n+1), writing n=2^r*u-1, u odd positive. Its endpoint is 3^r*u-1. If this is 2 mod 4, F(n)=0. Otherwise it is 4z with z=2 mod 3 (because r>=1), and F(n)=E(z).

For a fixed target z, the entire inverse fibre of odd n with endpoint 4z consists of exactly

    n_r = 2^r*(4z+1)/3^r - 1,  1<=r<=R(z).

Indeed u=(4z+1)/3^r must be odd positive integral, which is equivalent to the displayed r bounds; conversely these parameters give the exact odd run and endpoint. Different r give distinct n_r (the quantities n_r+1 decrease strictly as r grows). Different z give disjoint fibres by uniqueness of the odd-run endpoint.

Two important cost bounds:

* ell(z)<=2*ell(n_r). In fact (n_r+1)^2=4^r*u^2>=3^r*u=4z+1; hence n_r>sqrt(z) for z>=2, and the bit-length inequality follows.
* If r<R(z), then 3 divides u, so n_r=2 mod 3. Thus at most one fibre member is divisible by 3: the maximal member in the index r, n_R=mstar(z), whose 3-adic valuation is J(z). This is a statement about the largest r, not the largest numerical origin.

Consequently the odd-birth budget is bounded by

    sum_{n odd} beta(n)/ell(n)
       <= sum_{n odd} F(n)/ell(n)
       <= sum_{z=2 mod 3} (2 R(z)/ell(z))*E(z).          (1)

This uses exact transport and no probabilistic frequency assumptions.

## 3. Dyadic-ray compression via tripling

For an odd positive u with 3 not dividing u, define bits

    b_j = p(u) XOR p(3^j*u), j>=0, b_0=0,
    h_j = F(3^j*u), j>=0.

These depend on u, suppressed in notation. Every positive odd m has a unique decomposition m=3^s*u, s>=0, u odd and coprime to 3. For this m define e_a=E(2^a*m) for a>=0. Then for all t>=0,

    e_(2t)   = b_s XOR b_(s+t+1) XOR h_(s+t+1),
    e_(2t+1) = b_s XOR b_(s+t+1).                       (2)

Proof: T^2(6*4*v+1)=6*3*v+1 for every v>=1, so iterating gives p(6*4^t*m+1)=p(6*3^t*m+1). The latter is p(3^(t+1)*m) XOR F(3^(t+1)*m). For the odd exponent, the same iteration gives p(12*4^t*m+1)=p(12*3^t*m+1)=p(9*3^t*m+1)=p(3^(t+1)*m), where the last equality uses the odd shortcut and doubling invariance. In both cases p(2^a*m)=p(m). Substitution of m=3^s*u gives (2).

For each u and j>=1, define the one chosen target gate

    z_j(u) = 2^(2j-1)*u if u=1 mod 3,
             2^(2j-2)*u if u=2 mod 3,
    G_j(u) = E(z_j(u)).

These z_j give every positive z=2 mod 3 exactly once, by stripping powers of 2 and using the parity of v2(z). In particular j=floor(v2(z)/2)+1. Equation (2) with s=0 gives G_j=b_j in the first case, and G_j=b_j XOR h_j in the second. As ordinary bits,

    b_j <= G_j+h_j.                                     (3)

The essential point is that all dyadic rays, including the rays whose odd part is divisible by 3, are controlled by one family of target gates and odd midpoint defects. Those odd defects already have the explicit transport of section 2.

## 4. Count only births, not persistent defects

For even n, d(n)=F(n/2), so beta(n)=F(n)*(1-F(n/2)). This is zero when n=2m with m odd. On the dyadic ray n=2^(a+2)*m, m odd and a>=0, it is exactly

    beta(n)=e_a*(1-e_(a-1)), with e_(-1)=0,

since F(2m)=0. Thus births are positive transitions of the e-sequence, not its mass. A permanently nonzero e-sequence creates no repeated births.

For fixed u, sum over s>=0 and a>=0. By (2), positive transitions are bounded by the XOR difference of consecutive bits, which as an ordinary bit is bounded by the sum of its inputs. The initial transition a=0 costs at most b_s+b_(s+1)+h_(s+1). The transition 2t -> 2t+1 costs exactly at most h_(s+t+1). The transition 2t+1 -> 2t+2 costs at most b_(s+t+1)+b_(s+t+2)+h_(s+t+2).

Count occurrences of index j>=1 over these three types:
- initial: b_j occurs twice, h_j once;
- even to odd: h_j occurs j times;
- odd to even: b_j occurs j+(j-1) times, h_j occurs j-1 times.

Hence the unweighted number of even births is at most sum_{u,j>=1} ((2j+1)*b_j+2j*h_j). The same count gives a weighted bound. At any occurrence of index j the birth n=2^(a+2)*3^s*u has ell(n)=ell(3^s*u)+a+2>=ell(u)+s+a+2>=ell(u)+j, since 3^s>=2^s and the indices above satisfy j<=s+a+2. Summing nonnegative terms gives

    B_even <= sum_{u,j>=1} ((2j+1)*b_j+2j*h_j)/(ell(u)+j)
           <= sum_{u,j>=1} ((2j+1)*G_j+(4j+1)*h_j)/(ell(u)+j),       (4)

using (3). All sums are over u odd coprime to 3 and j positive. This proof also applies to finite truncations of the index set and then monotone summation, without requiring convergence a priori.

## 5. The sparse-gate energy inequality

For z=z_j(u), write a=v2(z). Then ell(z)=ell(u)+a<=2*(ell(u)+j) and 2j+1<=a+3. The G_j coefficient in (4) is therefore at most 2*(a+3)/ell(z).

Each nonzero h_j with j>=1 is F(n) for the unique odd n=3^j*u divisible by 3. Section 2 maps it to the unique target z with odd-run endpoint 4z and necessarily n=mstar(z), j=J(z)>=1. There is at most one such h_j per z. Since ell(n)<=ell(u)+2j<=2*(ell(u)+j) and ell(z)<=2*ell(n), its coefficient in (4) is at most 4*(4J(z)+1)/ell(z). If J(z)=0, there is no such h_j contribution.

Combining (1) and (4),

    B(p) <= sum_{z=2 mod 3} E(z) *
      [2*(v2(z)+3)+2*R(z)+4*(4*J(z)+1)*[J(z)>=1]]/ell(z)
    <= 16*G(p).

The last coefficient comparison is elementary for a>=0, R>=1, J>=0. The explicit fibre weights may be used instead of the looser factor 16. No density assumption, unproved monotone orbit rank, or assertion that any particular unknown gate vanishes is used.

## 6. Consequences and genuine remaining gap

The preceding note proves B(p)=infinity for every nonconstant invariant label, using inverse rotation shadowing and the quantitative variation lower bound. Applying that theorem to the new upper bound yields G(p)=infinity for every such label. In particular:
- A nonconstant invariant label cannot have only finitely many failed PP-0008 gates. If all but finitely many orbit-meeting comparisons hold, take p to be the termination indicator; finite G would contradict nonconstancy.
- Even an infinite exceptional set can suffice, provided its arithmetic weights are summable. For example the infinite set z_j=18*2^(2^j)+5, j>=1, has v2(z_j)=0, R(z_j)=1, J(z_j)=0, ell(z_j)>=2^j. Indeed z_j=5 mod 18, so 4z_j+1=3 mod 9 and mstar(z_j)=1 mod 3. Thus sum W(z_j)<=sum 2/2^j<infinity. If all failed gate comparisons were contained in that set, full Collatz would follow; this is an example of an allowable exceptional set, not a claim that it contains the actual failures.
- Finite support also implies finitely many total births directly from the unweighted estimate in section 4 and finite odd fibres; the older qualitative local-variation rigidity then suffices, without the quantitative theorem.

The next high-value attack is to bound G on the exact residual target, not to repeat an argument that merely shows an individual midpoint defect moves to another large integer. The weights expose three distinct arithmetic costs: dyadic lift height, odd-run inverse-fibre multiplicity, and the exceptional divisible-by-three source. A useful sufficient estimate would be a summable upper bound on the weighted gate failures by logarithmic size bands. Neither their frequency nor a global upper bound is proved here; for a nonconstant label the theorem instead forces divergence of G. This reduction does not show the remaining gate problem is easier in a complexity sense or a historical novelty.

Formalization queue: transport F through odd runs; inverse fibre enumeration and unique 3-divisible member; dyadic ray identities; weighted transition count; nonnegative series comparison; then compose with separately certified rigidity when available. Lean and lake were not installed locally. No kernel/axiom audit. The external source mapping remains separate. Research-only PR, not merged.

## 7. Executed exact replay

Python 3 standard library; exact integers and rational energies. Tests arithmetic and finite combinatorial inequalities on arbitrary formal bits, not actual unknown orbit labels.

```python
from collections import Counter
from random import Random
from fractions import Fraction

def T(n): return (3*n+1)//2 if n%2 else n//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def valuation(n,p):
    assert n>0
    r=0
    while n%p==0: n//=p; r+=1
    return r

N=100_000
observed={}
for n in range(1,N+1,2):
    r=valuation(n+1,2); y=it(n,r)
    assert y==3**r*((n+1)//2**r)-1 and y%2==0
    assert it(2*n+1,r)==2*y+1
    if y%4==2:
        m=y//2; assert m%2==1 and it(2*y+1,2)==2*it(m,1)
        assert T(2*y+1)==4*T(m)
    else:
        z=y//4; assert z%3==2 and T(2*y+1)==2*(6*z+1)
        R=valuation(4*z+1,3)
        assert 1<=r<=R and n==2**r*((4*z+1)//3**r)-1
        assert z.bit_length()<=2*n.bit_length()
        assert r==R or n%3!=0
        observed[n]=z
fibres=0; maxfib=0
for z in range(2,N+1,3):
    R=valuation(4*z+1,3); maxfib=max(maxfib,R)
    for r in range(1,R+1):
        n=2**r*((4*z+1)//3**r)-1
        assert n>0 and n%2==1 and valuation(n+1,2)==r
        assert it(n,r)==4*z and it(2*n+1,r)==8*z+1
        assert r==R or n%3!=0
        assert z.bit_length()<=2*n.bit_length()
        if n<=N: assert observed[n]==z
        fibres+=1

rays=0
for m in range(1,2000,2):
    for t in range(16):
        assert it(6*4**t*m+1,2*t)==6*3**t*m+1
        assert it(12*4**t*m+1,2*t+2)==9*3**t*m+1
        assert 9*3**t*m+1==2*T(3**(t+1)*m)
        rays+=1

rng=Random(20261210)
trials=2048
for trial in range(trials):
    u=rng.randrange(1,100000,2)
    while u%3==0: u+=2
    J=rng.randrange(1,33)
    b=[0]+[rng.randrange(2) for _ in range(J)]
    h=[rng.randrange(2) for _ in range(J+1)]
    G=[0]+[(b[j] if u%3==1 else b[j]^h[j]) for j in range(1,J+1)]
    counts=Counter(); energy=Fraction(0); births=0
    for s in range(J):
        m=3**s*u; prev=0
        for j in range(s+1,J+1):
            for a,e in [(2*(j-s-1),b[s]^b[j]^h[j]),(2*(j-s-1)+1,b[s]^b[j])]:
                if e and not prev:
                    births+=1; energy+=Fraction(1,m.bit_length()+a+2)
                prev=e
    budget=sum((2*j+1)*b[j]+2*j*h[j] for j in range(1,J+1))
    weighted=sum((Fraction((2*j+1)*b[j]+2*j*h[j],u.bit_length()+j) for j in range(1,J+1)),Fraction(0))
    gatebudget=sum((Fraction((2*j+1)*G[j]+(4*j+1)*h[j],u.bit_length()+j) for j in range(1,J+1)),Fraction(0))
    assert births<=budget and energy<=weighted<=gatebudget
    for j in range(1,J+1):
        z=(1<<(2*j-1 if u%3==1 else 2*j-2))*u
        assert z%3==2 and j==valuation(z,2)//2+1
        assert Fraction(2*j+1,u.bit_length()+j)<=Fraction(2*(valuation(z,2)+3),z.bit_length())

for j in range(1,13):
    z=18*(1<<(1<<j))+5; R=valuation(4*z+1,3)
    n=2**R*((4*z+1)//3**R)-1
    assert z%3==2 and valuation(z,2)==0 and R==1 and valuation(n,3)==0
    assert z.bit_length()>=1<<j
print('odd inputs',N//2,'nonzero-gate-capable',len(observed),'inverse fibre entries',fibres,'max R',maxfib)
print('dyadic ray identities',rays,'formal-bit budget trials',trials,'sparse family checks',12)
```

Observed output:

    odd inputs 50000 nonzero-gate-capable 25002 inverse fibre entries 49997 max R 10
    dyadic ray identities 16000 formal-bit budget trials 2048 sparse family checks 12

"Nonzero-gate-capable" counts arithmetic inputs whose F transports to E rather than the identically zero case; it does NOT count observed nonzero defects or counterexamples. All tested actual integers may terminate. The 2,048 formal-bit tests check finite triangular truncations of the inequality for arbitrary binary sequences. They are not kernel certificates or evidence for a universal finite energy upper bound.
