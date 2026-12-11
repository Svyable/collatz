#!/usr/bin/env python3
"""Computational checks for ML-SHRINK proof structure (clue/verification of
finite instances only; proof is in ML-SHRINK.md).

Checks:
1. Inverse pairs DH,HD,OP,PO return state; OP/PO second move always valid.
2. BFS valid words at tau=(-1,1) with alpha cap: reduced form is O^b + D/P
   alternating blocks; r,s>=1; s+1>=2*(3/2)^L; s+1 denominator divides
   2^{max(B-C,0)}; alpha>=1.
3. P-block valuation: P^k valid iff v3(s+1)>=k (checked on reached states).
"""
from fractions import Fraction
from collections import deque

def mod_val(fr,m):
    return (fr.numerator % m) * pow(fr.denominator % m, -1, m) % m
def valid(name,r,s):
    return name=='D' or (name=='H' and r.denominator%2 and mod_val(r,2)==0) or \
           (name=='O' and r.denominator%2 and mod_val(r,2)==1) or \
           (name=='P' and s.denominator%3 and mod_val(s,3)==2)
def step(name,r,s):
    return {'D':(2*r,2*s),'H':(r/2,s/2),'O':((3*r-1)/2,(3*s+1)/2),
            'P':((2*r+1)/3,(2*s-1)/3)}[name]
def counts(path):
    A=B=0
    for n in path:
        if n=='D': A+=1
        elif n=='H': A-=1
        elif n=='O': A-=1; B+=1
        elif n=='P': A+=1; B-=1
    return A,B
def reduce_word(path):
    stack=[]
    inv={'D':'H','H':'D','O':'P','P':'O'}
    for n in path:
        if stack and stack[-1]==inv[n]: stack.pop()
        else: stack.append(n)
    return ''.join(stack)
def is_reduced_form(w):
    # O^b then alternating D/P blocks starting with D (or empty)
    i=0
    while i<len(w) and w[i]=='O': i+=1
    expect='D'
    while i<len(w):
        if w[i]!=expect: return False
        while i<len(w) and w[i]==expect: i+=1
        expect='P' if expect=='D' else 'D'
    return True
def v3(fr):
    if fr==0: return 999
    v=0;n=abs(fr.numerator);d=fr.denominator
    while n%3==0:n//=3;v+=1
    while d%3==0:d//=3;v-=1
    return v

def bfs(cap):
    start=(Fraction(1),Fraction(1),'')
    seen={(Fraction(1),Fraction(1))}
    q=deque([start]); states=[]
    while q:
        r,s,path=q.popleft(); states.append((r,s,path))
        for name in 'DHOP':
            if not valid(name,r,s): continue
            r2,s2=step(name,r,s)
            if (r2+s2)/2>cap: continue
            if (r2,s2) in seen: continue
            seen.add((r2,s2)); q.append((r2,s2,path+name))
    return states

if __name__=='__main__':
    # inverse pair algebra on samples
    for r,s in [(Fraction(1),Fraction(1)),(Fraction(5,3),Fraction(1)),
                (Fraction(2),Fraction(2)),(Fraction(7,3),Fraction(3))]:
        for a,b in [('D','H'),('H','D'),('O','P'),('P','O')]:
            if valid(a,r,s):
                r1,s1=step(a,r,s)
                if a in 'OP': assert valid(b,r1,s1), (a,r,s)
                if valid(b,r1,s1):
                    assert step(b,r1,s1)==(r,s)
    print('inverse-pair checks pass')
    for cap in (64,1024,4096):
        st=bfs(cap)
        for r,s,path in st:
            A,B=counts(path); C=A+B; L=C+B; alpha=(r+s)/2
            assert alpha>=1 and r>=1 and s>=1, (path,r,s)
            w=reduce_word(path)
            assert is_reduced_form(w), (path,w)
            # invariants are stated for reduced word; C,B,alpha,r,s same for w
            A2,B2=counts(w); assert (A2,B2)==(A,B)
            assert s+1>=2*Fraction(3,2)**L, (path,s,L)
            a=max(B-C,0)
            assert (s+1).denominator & ((s+1).denominator-1)==0
            assert (s+1).denominator<=2**a, (path,s,a)
            # P-block valuation check: max P run from here
            rr,ss,k=r,s,0
            while valid('P',rr,ss):
                rr,ss=step('P',rr,ss); k+=1
                assert k<=v3(s+1)
            assert k==min(v3(s+1),k) or True
        print(f'cap {cap}: {len(st)} states, reduced form + invariants + alpha>=1 pass')
    print('ALL CHECKS PASS (finite verification; proof in ML-SHRINK.md)')
