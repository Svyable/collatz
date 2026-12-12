# Principia (2;1,4) reactivation and PP-0008 bridge reconnaissance

Date 2026-12-10 UTC. External reduction source inspected; independent compilation and transitive axiom audit initiated, not yet certified. Adjacent bridges are independent exact affine certificates; no new coverage of Principia's actual residual asserted. PP-0008 and Principia stay separate tracks pending exact audited integration.

## Provenance and explicit claims

Upstream https://github.com/PrincipiaMathOrg/collatz-low-clocks/pull/8, immutable head 11eed2df36508618af4ec2a3df933af752e8d6d2. Lean v4.36.0; Mathlib v4.36.0 pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 in lake-manifest.json (all inherited revisions also pinned there).

OneFamilyReduction.lean blob 25a63bf2f4434cf7fb3a4ac425b629a788e35b0c, exact theorem:
```lean
theorem collatz_iff_profile214 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1)
```
This is full positive termination, not just escape exclusion. Direct imports: OneFamilyReductionCore, Collatz.Ledger.BasinDensityBridge, Collatz.Ledger.PhaseCorrection. The source describes kernel-checked 12,188 residue-tree rows and 3,800 distinct words; those counts are source claims, not independently recounted here.

OneFamilyStepBridge.lean blob 928dc9c27ae4e7833b4c2fe6db38b6aee5cc4557, exact theorem:
```lean
theorem collatz_iff_stepOn_residual11 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual11
```
Direct imports: OneFamilyTernaryGateReturn, OneFamilyPaperSourceRule, OneFamilyPaperRequestBounds, TriplingFullHorizonResidual. Residual11(B) := Residual4(B) ∧ ¬Class11(B). Residual4(B) := test4(B/144) = false, with test4(k) := TriplingSymmetricResidual.test k || fullPair k; fullPair checks two short ancestor searches from B and 9B−1, each at horizon B.log2+1. Class11(B) := ∃ t, B=10+144*(12374+19683*t) and S(gateA t) and S(gateB t), where gateA(t)=10+144*(10300+16384*t), gateB(t)=10+144*(7725+12288*t).

The actual open statement is not just termination of all B satisfying Residual11: StepOn quantifies over EVERY shortcut-invariant predicate P, positive B with S(B) AND Residual11(B), and TriplingAgreementBelowWith V P B, and asks P(B) ↔ P(9B−1). S is the sparse predicate from paperRequests, with fuel Nat.size. Rank V(B)=B when S(B), and 9*196609*B otherwise. S membership amounts to a surviving request ray with positive parent stride, parent equal to B, B≡10 mod 144, and a source failing its bounded descent test.

## Independent build

In the pinned upstream checkout, run:
```sh
lake exe cache get
lake build +Collatz.Community.Ledger.OneFamilyReduction
lake build +Collatz.Community.Ledger.OneFamilyStepBridge
lake build +Collatz.Community.Ledger.OneFamilyNormalForm
```
For each target use a fresh audit file importing that module and #check @CollatzConjecture.<module>.<theorem>, #print axioms CollatzConjecture.<module>.<theorem>. Allow only standard propext, Classical.choice, Quot.sound, reject sorryAx and every other axiom. The independent GitHub Actions matrix https://github.com/Svyable/collatz/actions/runs/48488172656 executes these steps from the exact source checkout, including the pinned manifest, and checks the named theorems. The full build and its dependency closure/axiom result were not yet observed at writing. Upstream PR #8 says its ordinary CI only builds collatz_conjecture_of_remainingLowClocks and its imports; do not substitute that CI status for these explicit targets.

### Independent audit checkpoint (2026-12-10 UTC)

Observed the target-specific logs of run [48488172656](https://github.com/Svyable/collatz/actions/runs/48488172656), not merely the upstream CI badge.

| Target | Explicit build | Named theorem axiom output | Gate |
|---|---|---|---|
| [Profile214](https://github.com/Svyable/collatz/actions/runs/48488172656/job/148952167663) | Passed | propext, Classical.choice, Quot.sound | Automated parser failed on line breaks and universe suffixes |
| [Adjacent](https://github.com/Svyable/collatz/actions/runs/48488172656/job/148952168004) | Passed | propext, Classical.choice, Quot.sound | Automated parser failed on universe suffixes |
| [Residual11 StepOn](https://github.com/Svyable/collatz/actions/runs/48488172656/job/148952168223) | Failed | Not reached | Unverified; failure cause not established from available logs |

The first two named theorems have independent kernel-build and standard-axiom evidence; the matrix itself did not pass. The branch already disables universe printing and strips whitespace and universe suffixes before applying the unchanged strict whitelist. Re-run the matrix at the new head. The third target requires an actual successful build and named transitive audit before using the equivalence as a certified reduction. Do not infer that a failed build refutes the mathematical statement.

## Adjacent bridge attack

OneFamilyNormalForm.adjacent (at pinned upstream revision) reduces the gate at B=3178+4608j to P(4525+6561j) ↔ P(4526+6561j), **provided** Q holds at Bsmall=298+432j. Bsmall<B always. However the sparse rank is not numerical rank off S. Only if S(Bsmall) has been proved may the sparse below hypothesis immediately pay Q(Bsmall); otherwise a separate argument must establish it. No rank import or automatic smaller-number inference.

For the shortcut T, two uniform identities:
- x=4q with q positive odd: T^3(x)=T^3(x+1)=(3q+1)/2 (words 001 and 100).
  Applied to j=7 mod 8, x=4525+6561j=50452+52488t, q=12613+13122t, common point 18920+19683t.
- x=16q+2: T^4(x)=T^4(x+1)=9q+2 (words 0101 and 1100).
  Applied to j=5 mod 16, x=37330+104976t, q=2333+6561t, common point 20999+59049t.

For any shortcut-invariant P, an exact meeting proves equality of labels, not merely termination for sampled starts. These first two cylinders cover 3/16 of the j residues. The independent affine enumeration through depth 16 finds 780 prefix-disjoint cylinders covering 25241/65536 j residues (38.5147%). The original gate pair B,9B−1 on the same subfamily has no synchronous affine meeting at depth <=16 by this algorithm. This does not rule out other bridges or unequal-length pointwise meetings.

No claim that any of these cylinders intersects the LIVE S∩Residual11 after pruning or is new to Principia. The genuine reduction target is the intersection, subject to the smaller-gate payment condition. A successful search must remove at least one previously open obligation in that exact domain, not just report a raw residue count. Conversely a zero overlap is an informative negative result. The source's claims and the independent bridge certificates are not merged into the certified engine.

## Exact replay (executed independently with BigInt)

Save as replay.cjs, run node replay.cjs. For each accepted cylinder replay the full affine identity at its own modulus, checking parity invariance on every step and disjoint coverage by the minimal prefix convention.

```js
const K=16,M=1n<<BigInt(K);
function audit(a,b,c,d){
  const leaves=new Map();let covered=0;
  const st=(A,B)=>B&1n?[3n*A/2n,(3n*B+1n)/2n]:[A/2n,B/2n];
  for(let j=0n;j<M;j++){
    let A=c*M,B=a+c*j,C=d*M,D=b+d*j,p='',q='';
    for(let k=1;k<=K;k++){
      if(A%2n||C%2n)throw Error('nonuniform parity');
      p+=String(B&1n);q+=String(D&1n);
      [A,B]=st(A,B);[C,D]=st(C,D);
      if(A===C&&B===D){
        const r=j%(1n<<BigInt(k)),key=k+':'+r;
        if(!leaves.has(key))leaves.set(key,{k,r,p,q});
        covered++;break;
      }
    }
  }
  function aff(A,B,w){
    for(const bit of w){
      if(A%2n||String(B&1n)!==bit)throw Error('bad word');
      [A,B]=st(A,B);
    }
    return [A,B];
  }
  let count=0;const hist={};const seen=new Set();
  for(const z of leaves.values()){
    const m=1n<<BigInt(z.k);
    const l=aff(c*m,a+c*z.r,z.p),h=aff(d*m,b+d*z.r,z.q);
    if(l[0]!==h[0]||l[1]!==h[1])throw Error('bad affine lift');
    for(let j=z.r;j<M;j+=m){
      if(seen.has(j))throw Error('overlapping cylinder');seen.add(j);
    }
    count+=2**(K-z.k);hist[z.k]=(hist[z.k]||0)+1;
  }
  if(covered!==count||count!==seen.size)throw Error('bad count');
  return {count:leaves.size,covered,hist};
}
const adjacent=audit(4525n,4526n,6561n,6561n);
const original=audit(3178n,28601n,4608n,41472n);
if(adjacent.count!==780||adjacent.covered!==25241||original.count!==0)throw Error('replay mismatch');
console.log({adjacent,original});
```

Observed adjacent histogram: 3:1, 4:1, 5:2, 6:2, 7:3, 8:4, 9:6, 10:11, 11:19, 12:34, 13:60, 14:106, 15:190, 16:341. Original: zero. This is exact affine arithmetic, not a Lean proof or global Collatz result.
