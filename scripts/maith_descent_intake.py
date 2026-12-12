#!/usr/bin/env python3
"""Replay mAIth Profile214 JSON; emit only fixed-template Lean from validated integers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

MAX_BYTES = 2_000_000
MAX_STEPS = 2000
PREMISE = 'For a shortcut-invariant P, all positive x with 196609*x <= B satisfy P(x) iff P(1).'
LIMITATION = 'No sparse admission, residual membership, Lean certification or universal coverage is established by this artifact.'
NAMES = ['MaitheIntake.candidate_valid', 'MaitheIntake.candidate_comparison']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def validate(k, cap):
    if type(k) is not str or not re.fullmatch(r'(0|[1-9][0-9]{0,29})', k):
        raise ValueError('Expected canonical nonnegative parameter of at most 30 digits')
    if type(cap) is not int or not 0 <= cap <= MAX_STEPS:
        raise ValueError('Invalid step cap')

def artifact(k, cap):
    validate(k, cap)
    b = 10 + 144*int(k)
    bound = b//196609
    def arm(n):
        values = [str(n)]
        for i in range(cap+1):
            if n <= bound:
                return dict(values=values, endpoint=str(n), steps=i)
            if n == 1 or i == cap:
                break
            n = n//2 if n%2 == 0 else (3*n+1)//2
            values.append(str(n))
        return dict(values=values, endpoint=None, steps=None)
    left,right = arm(b),arm(9*b-1)
    return dict(schemaVersion=1,problem='collatz',kind='profile214-forward-descent',
                map='shortcut',evidence='bounded-computational-candidate',
                parameter=k,maxSteps=cap,parent=str(b),bound=str(bound),
                left=left,right=right,found=left['endpoint'] is not None and right['endpoint'] is not None,
                premise=PREMISE,limitation=LIMITATION)

def unique_pairs(pairs):
    out = {}
    for key,value in pairs:
        if key in out:
            raise ValueError('Duplicate JSON key')
        out[key] = value
    return out

def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False)

def read_candidate(path):
    with Path(path).open('rb') as stream:
        data = stream.read(MAX_BYTES+1)
    if len(data)>MAX_BYTES:
        raise ValueError('Candidate exceeds byte limit')
    obj=json.loads(data,object_pairs_hook=unique_pairs)
    if not isinstance(obj,dict):
        raise ValueError('Expected JSON object')
    expected=artifact(obj.get('parameter'),obj.get('maxSteps'))
    if canonical(obj)!=canonical(expected):
        raise ValueError('Candidate differs from exact replay or schema')
    return expected

def lean_source(a):
    if not a['found']:
        raise ValueError('No two-arm witness')
    # No user text enters Lean; reconstruct only canonical decimal integers.
    b,l,u,h,v=map(int,(a['parent'],a['left']['steps'],a['left']['endpoint'],a['right']['steps'],a['right']['endpoint']))
    return f"""import Collatz.PrincipiaDescent
namespace MaitheIntake
open Collatz.PrincipiaDescent
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem candidate_valid : Valid ⟨{b}, {l}, {u}, {h}, {v}⟩ := by
  unfold Valid
  decide

theorem candidate_comparison {{P : ℕ → Prop}}
    (hp : ∀ n, P n ↔ P (collatzStep n))
    (paid : ∀ x, 0 < x → 196609 * x ≤ {b} → (P x ↔ P 1)) :
    P {b} ↔ P (9 * {b} - 1) := by
  exact comparison_of_valid (c := ⟨{b}, {l}, {u}, {h}, {v}⟩) hp paid candidate_valid

end MaitheIntake
#print axioms MaitheIntake.candidate_valid
#print axioms MaitheIntake.candidate_comparison
"""

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def write_json(path,obj):
    Path(path).write_text(json.dumps(obj,indent=2,ensure_ascii=True)+'\n',encoding='utf-8')

def prepare(args):
    a=read_candidate(args.candidate) if args.candidate else artifact(args.parameter,args.cap)
    out=Path(args.out)
    out.mkdir(parents=True,exist_ok=False)
    write_json(out/'candidate.json',a)
    if a['found']:
        (out/'Candidate.lean').write_text(lean_source(a),encoding='utf-8')
    print('found='+str(a['found']).lower())
    if args.github_output:
        with open(args.github_output,'a',encoding='utf-8') as f:
            f.write('found='+str(a['found']).lower()+'\n')

def audit_log(log):
    observed={}
    for name in NAMES:
        matches=re.findall(re.escape("'"+name+"'")+r" depends on axioms: \[([^\]]*)\]",log)
        free=log.count("'"+name+"' does not depend on any axioms")
        if len(matches)+free!=1:
            raise ValueError('Missing or ambiguous axiom report: '+name)
        axioms={s.strip() for s in matches[0].split(',') if s.strip()} if matches else set()
        if not axioms<=ALLOWED:
            raise ValueError('Unexpected axiom: '+name)
        observed[name]=sorted(axioms)
    return observed

def receipt(args):
    out=Path(args.out)
    a=read_candidate(out/'candidate.json')
    result=dict(schemaVersion=1,problem='collatz',kind='profile214-intake-receipt',
                candidateSha256=digest(out/'candidate.json'),parameter=a['parameter'],maxSteps=a['maxSteps'],
                sourceCommit=os.environ.get('GITHUB_SHA','local'),
                event=os.environ.get('GITHUB_EVENT_NAME','local'),
                workflowRun=os.environ.get('GITHUB_RUN_ID','local'),
                toolchain=Path('lean-toolchain').read_text().strip(),
                premise=PREMISE,limitation='Finite arithmetic and a conditional comparison only; no sparse admission, novelty, residual coverage or universal Collatz proof.')
    if a['found']:
        proof=out/'Candidate.lean'
        if proof.read_text(encoding='utf-8')!=lean_source(a):
            raise ValueError('Generated proof differs from fixed template')
        log=out/'lean.log'
        result.update(status='kernel-replay-passed',proofSha256=digest(proof),logSha256=digest(log),
                      axioms=audit_log(log.read_text(encoding='utf-8')))
    else:
        if (out/'Candidate.lean').exists() or (out/'lean.log').exists():
            raise ValueError('No-witness output must not contain proof or log')
        result.update(status='no-witness-within-bound')
    write_json(out/'receipt.json',result)
    print(result['status'])

def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    a=sub.add_parser('prepare')
    g=a.add_mutually_exclusive_group(required=True)
    g.add_argument('--candidate')
    g.add_argument('--parameter')
    a.add_argument('--cap',type=int,default=500)
    a.add_argument('--out',required=True)
    a.add_argument('--github-output')
    z=sub.add_parser('receipt')
    z.add_argument('--out',required=True)
    args=p.parse_args()
    (prepare if args.command=='prepare' else receipt)(args)
if __name__=='__main__':
    main()
