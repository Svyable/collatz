# Proof-space calculus: explicit premise transport

Status: Lean candidates until the dedicated kernel replay and transitive axiom audit pass. No Collatz or Erdős solution claimed.

## Pin and backward skeleton

Canonical formal-conjectures main AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e; Collatz main README blob df4a6cbb27400c07edfa75e764e62cfea3e16471; pinned Lean and Mathlib v4.35.0-rc2. Existing proof-space note #27 head b4e21731e3f37379bb95122aa6ff79f81f20f514. The original universal Collatz goal is unchanged. PaidConnectivity (#18 merged) already handles arbitrary paid paths; #25 develops gate-birth filtrations, #24 basin floors, and #26 affine defect geometry. This isolated module is a generic accounting and soundness layer, not another orbit relation.

Selected gap: ordinary set coverage treats conditional certificates as if they were unconditional. Pin a Rule with domain, cost, dependency relation and a proof that every dependency decreases the ambient rank, plus the soundness implication. No global rank proof or residual classifier is assumed by its definition. Backward skeleton for a universal theorem: goal for all x <- close under well-founded rank <- (outside-domain discharge, residual discharge, sound covered rules). To lift a rule from representation beta to alpha, a map f must pull back **every actual dependency** to a strictly earlier point; equality of final expressions or a map of domains alone does not suffice.

## Exact structural statements

- covered_union, residual_union: pointwise disjoint marginal decomposition on any domain, independent of finite sampling.
- bounded_mono, covered_iff_exists_budget, first_budget: threshold characterization of first certified cost (not the actual earliest numerical orbit meeting). No uniform budget follows from pointwise finite budgets.
- pay, minimal_failure_residual, close: rank-safe elimination, with the residual implication in the correct direction. The well-foundedness and remaining discharge hypotheses are explicit; no solution is asserted.
- liftRule, lift_domain_cost: local lifting of dependencies plus exact preimage of the certificate domain and preservation of the stated cost. Cost is a label, not a claim of preserving proof term size. Surjectivity alone is insufficient unless the lift is earlier in the rank. Conversely global surjectivity is unnecessary when the actual dependencies all lift.
- mass_union, mass_mono, marginal, budget_mass_mono: finite exact counting by indicator sums. No double counting of overlaps; no positivity-of-density shortcut.
- finite_sample_not_global: explicit model separating complete finite coverage from universal discharge.

## Nonvacuity, adversarial tests, scope

For unconditional certificates take deps empty. For rank-paid orbit comparisons, take deps equal to the paid earlier comparison obligations; the existing soundness theorem must be supplied. For a finite sample of N natural numbers, the predicate x<N holds on every sampled point but fails at N, so even 100% sample coverage cannot discharge the universal theorem. To see why dependency lifting matters, use beta={a,b}, alpha={b}, f inclusion, with goal(a)=false and goal(b)=false. A rule covering b and depending on a is sound (false implies false), but pulling back the domain alone would give an unsound empty-premise rule at b. No dependency lift exists. For Erdős #517, any proposed finite-jet bridge must explicitly carry its infinite-scale compatibility obligation; the finite-jet extension obstruction in #27 precludes silently dropping it.

Exact JS finite regression executed in this cycle: all 65,536 ordered pairs of subsets of an 8-point space satisfy |A union B|=|A|+|B minus A|; all 1,562,500 threshold comparisons for two 4-point cost vectors with costs 0,1,2,3 or uncovered and thresholds 0..3 satisfied monotonicity of the pointwise minimum. Reproduce in JS:
```js
let pairs=0,thresholds=0;
for(let a=0;a<256;a++)for(let b=0;b<256;b++){
  let c=x=>{let t=0;while(x){t+=x&1;x>>>=1}return t};
  if(c(a|b)!==c(a)+c(b&~a))throw Error("mass");pairs++;
}
for(let k=0;k<625;k++){
  let a=Array.from({length:4},(_,i)=>Math.floor(k/5**i)%5);
  for(let l=0;l<625;l++){
    let b=Array.from({length:4},(_,i)=>Math.floor(l/5**i)%5);
    for(let n=0;n<4;n++){
      if(a.filter(x=>x<=n).length>a.filter((x,i)=>Math.min(x,b[i])<=n).length)
        throw Error("threshold");
      thresholds++;
    }
  }
}
console.log(pairs,thresholds);
```
These are regression checks, not kernel proofs.

## Certification and next gap

Run lake --wfail build Collatz.ProofSpace and lake env lean -DwarningAsError=true Collatz/ProofSpace.lean; audit all 15 printed declarations against the standard axiom allowlist, using the dedicated workflow. Local lean/lake absent. No local mathlib source scan or #check was possible; APIs used are standard candidates and must be validated in CI. The module is isolated and explicitly built, with no changes to existing root imports. No upstream changes, literature search or third-party contact. Next: actual adapters to the pinned Residual11 rank and a cross-burner certificate schema after CI; no new residual membership or uniform bound proven in this cycle.
