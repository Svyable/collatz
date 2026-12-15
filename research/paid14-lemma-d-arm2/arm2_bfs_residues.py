#!/usr/bin/env python3
"""Exact BFS for arm-2 uniform words A2(j)=4526+6561j -> 9B(j)-1=28601+41472j
on subclasses j = mod*k + r. State (A,B): x = A*k + B. Moves D/H/O/P valid
for all k iff: D always; H iff A,B even; O iff A even, B odd;
P iff 3|A and B = 2 (mod 3). Target (41472*mod, 28601+41472*r).
Slope exponents: e2 = #D-#H-#O+#P (target 9), e3 = #O-#P (target -4),
used only for exact remaining-depth pruning.
"""
from collections import deque
def search(mod,r,maxdepth=29):
    start=(6561*mod,4526+6561*r); target=(41472*mod,28601+41472*r)
    q=deque([(start[0],start[1],0,0,"")]); seen={(start[0],start[1])}
    while q:
        A,B,e2,e3,w=q.popleft()
        if (A,B)==target and w: return w
        if len(w)>=maxdepth: continue
        rem=maxdepth-len(w)-1
        moves=[('D',2*A,2*B,e2+1,e3)]
        if A%2==0 and B%2==0: moves.append(('H',A//2,B//2,e2-1,e3))
        if A%2==0 and B%2==1: moves.append(('O',3*A//2,(3*B+1)//2,e2-1,e3+1))
        if A%3==0 and B%3==2: moves.append(('P',2*A//3,(2*B-1)//3,e2+1,e3-1))
        for m,A2,B2,f2,f3 in moves:
            if abs(f2-9)>rem or abs(f3+4)>rem: continue
            if f2>16 or f2<-8 or f3>8 or f3<-11: continue
            if abs(B2)>50000000: continue
            if (A2,B2) in seen: continue
            seen.add((A2,B2)); q.append((A2,B2,f2,f3,w+m))
    return None
for mod in [16,32,64]:
    hits={}
    for r in range(mod):
        w=search(mod,r)
        if w: hits[r]=w
    print("mod",mod,"hits",len(hits),sorted(hits)[:40])
    for r,w in list(hits.items())[:10]: print(" ",r,w)
