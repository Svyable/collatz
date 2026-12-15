# Obstruction duality and representation escape

Canonical operating standard: Svyable/formal-conjectures main AGENTS.md blob 6f3b9eab03dd442afa5014603b950a9f7841450e. Collatz main target unchanged (README blob df4a6cbb27400c07edfa75e764e62cfea3e16471 as previously pinned). Lean/mathlib v4.35.0-rc2. PR #30 at c66c38647d411cd144ee724ade0dbd6b868a4de9 has passed independent kernel replay and all 15 transitive axiom checks (run 48549148262, job 149161155783). This module is independent of that branch. Scan: #18 paid connectivity, #25 gate births, #28 boundary flux, #32 dyadic coalescence, #29 return map and #31 hitting falsification are distinct tracks. No external literature.

## Specification and selected gap

Universal Collatz and unconditional Erdős 517 are not altered. The immediate exact target is a proof-system-level iff: a rule extension strictly expands derivability iff at least one of its new rules concludes an old nonderivable point using only old derivable premises. This attacks the representation/obstruction question, not the arithmetic conjectures. Dependencies: inductive derivation -> closed-predicate soundness -> maximal obstruction -> escape theorem; simulation -> transport -> pullback obstruction. Rule system is a relation from premise sets to a conclusion, not a set of sampled claims. Inductive derivations can have infinite branching; finite search tests below concern finite systems only. For any application, rule soundness relative to actual mathematical goals must be separately proved.

## Paper proof and kernel candidates

The induction principle for Derives proves soundness for every closed predicate. Every obstruction has a closed complement, so it is disjoint from Derives. Conversely, if a nonderivable point had a rule with all premises derivable, the constructor would derive it. Thus the complement of Derives is the greatest obstruction. Simulation maps each source rule to a target rule whose premises lift to source premises; induction transports derivations and the same lifting proves obstruction pullback. Mere domain maps are insufficient. For an extension S, if no new rule fires from the old closure into its complement, the old closure is closed under both R and S, so their union cannot derive anything new. Conversely a firing rule constructs a new derivation using old derivations. This proves escape_iff in both directions; no independence or rank assumption. Soundness of applications still requires actual valid rules. The self-cycle example proves full rule-domain coverage may yield no derivations.

## Exact finite regression

For two points, enumerate the 8 possible (premise subset, conclusion) rules, hence 256 systems. Compute least closure by monotone iteration. All 65,536 ordered system-extension pairs satisfy escape_iff; all 1,024 system/subset pairs satisfy obstruction exclusion and maximality; all 126,994 valid simulations (among 262,144 system-pair/map triples) satisfy transport and pullback for each target obstruction. Executed in JS; not a kernel proof. Reproduce:
```js
function close(R){let a=0;for(;;){let b=a;for(let p=0;p<4;p++)for(let x=0;x<2;x++)if((R&(1<<(2*p+x)))&&(p&a)===p)b|=1<<x;if(a===b)return a;a=b}}
function obs(R,O){for(let p=0;p<4;p++)for(let x=0;x<2;x++)if((R&(1<<(2*p+x)))&&(O&(1<<x))&&!(p&O))return false;return true}
let esc=0,ob=0,sim=0;
for(let R=0;R<256;R++){let A=close(R);for(let O=0;O<4;O++){if(obs(R,O)&&(A&O))throw Error("obstruction");ob++}if(!obs(R,3^A))throw Error("max");for(let S=0;S<256;S++){let trigger=false;for(let p=0;p<4;p++)for(let x=0;x<2;x++)if((S&(1<<(2*p+x)))&&(p&A)===p&&!(A&(1<<x)))trigger=true;if((close(R|S)!==A)!==trigger)throw Error("escape");esc++;for(let f=0;f<4;f++){let im=x=>(f>>x)&1;let image=p=>((p&1)?1<<im(0):0)|((p&2)?1<<im(1):0);let ok=true;for(let p=0;p<4;p++)for(let x=0;x<2;x++)if(R&(1<<(2*p+x))){let exists=false;for(let q=0;q<4;q++)if((S&(1<<(2*q+im(x))))&&(q&image(p))===q)exists=true;if(!exists)ok=false}if(ok){if((image(A)&close(S))!==image(A))throw Error("simulation");for(let O=0;O<4;O++)if(obs(S,O)){let pre=(O&(1<<im(0))?1:0)|(O&(1<<im(1))?2:0);if(!obs(R,pre))throw Error("pullback")}sim++}}}}
console.log({esc,ob,sim})
```

## Certification and residual

New Lean candidates are in Collatz/ProofObstruction.lean with dedicated --wfail build, independent module replay and 13 transitive axiom checks. Local Lean unavailable; no local Mathlib scan or kernel replay. CI is required before calling them certified. No formal conjecture is solved or reduced by this generic result alone.

For Collatz, use the actual paid or orbit certificates to instantiate rule soundness and look for rules whose premises are already paid but whose conclusions are in the actual remaining filter. The exact sparse/Residual11 adapter and cofinal coverage remain open. For Erdős 517, the finite-jet obstruction from #27 survives changes of representation that only simulate the same finite-jet rules; a sound rule that genuinely uses cross-scale compatibility is needed. No formal instantiation for analytic jets is claimed. No publication, external literature or contact.
