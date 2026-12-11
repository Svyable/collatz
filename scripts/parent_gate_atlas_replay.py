#!/usr/bin/env python3
"""Exact affine chart search and replay. Not a universal convergence test."""
def forward(x, limit=40):
    a,b=x; seen=[]
    for _ in range(limit+1):
        if (a,b) in seen: break
        seen.append((a,b))
        if a%2: break
        if b%2: a,b=3*a//2,(3*b+1)//2
        else: a,b=a//2,b//2
    return seen

def inverse(x,limit=5):
    out={x:()}; layer=[x]
    for _ in range(limit):
        new=[]
        for a,b in layer:
            cand=[(2*a,2*b,'D')]
            if a%3==0 and (2*b-1)%3==0 and (2*b-1)//3>0:
                aa,bb=2*a//3,(2*b-1)//3
                if aa%2==0 and bb%2==1: cand.append((aa,bb,'I'))
            for aa,bb,w in cand:
                if (aa,bb) not in out:
                    out[aa,bb]=out[a,b]+(w,);new.append((aa,bb))
        layer=new
    return out

def search(d):
    M=3*2**d; results=[]
    for r in range(2**d):
        z=(M,3*r+2); h=(6*M,6*z[1]+1)
        L=forward(z); R=forward(h); Rset=set(R)
        if set(L)&Rset: continue
        cand={}
        for i,x in enumerate(L):
            for w,word in inverse(x).items():
                a,b=w
                if a<=M and 0<b<z[1] and a%3==0 and b%3==2:
                    cost=i+len(word)
                    if w not in cand or cost<cand[w][0]: cand[w]=(cost,i,word)
        for w,(cost,i,word) in cand.items():
            Rw=forward((6*w[0],6*w[1]+1)); meets=set(Rw)&Rset
            if meets:
                m=min(meets,key=lambda m:(Rw.index(m)+R.index(m),m))
                results.append((cost+Rw.index(m)+R.index(m),d,r,z,w,i,len(word),R.index(m),Rw.index(m)))
    return sorted(results)

ROWS=[
(6,29,192,89,108,50,6,2,5,1),(6,59,192,179,144,134,4,2,7,5),
(7,16,384,50,108,14,7,2,5,0),(7,76,384,230,144,86,5,2,8,5),
(7,103,384,311,192,155,5,4,8,7),(7,107,384,323,288,242,4,2,8,6),
(7,109,384,329,216,185,7,3,5,1),
(8,11,768,35,576,26,4,2,9,7),(8,44,768,134,288,50,5,2,9,6),
(8,48,768,146,216,41,8,3,5,0),(8,64,768,194,432,110,4,0,9,5),
(8,128,768,386,576,290,2,0,8,6),(8,162,768,488,192,122,2,0,9,7),
(8,199,768,599,384,299,5,4,9,8),(8,205,768,617,432,347,8,4,5,1),
(8,219,768,659,324,278,8,2,6,0),(8,224,768,674,576,506,2,0,9,7),
(8,232,768,698,108,98,8,2,7,1)]

if __name__=='__main__':
    selected=[]; seen=[]
    for d in range(2,9):
        rs={}
        for x in search(d): rs.setdefault(x[2],x)
        for r,x in sorted(rs.items()):
            if any(r%2**dd==rr for dd,rr in seen): continue
            _,d,r,(a,b),(c,e),i,j,k,l=x
            selected.append((d,r,a,b,c,e,i,j,k,l));seen.append((d,r))
    assert selected==ROWS, (selected,ROWS)
    checks=0; high=0
    for d,r,a,b,c,e,i,j,k,l in ROWS:
        assert a==3*2**d and b==3*r+2 and c%3==0 and e%3==2 and 0<e<b and c<=a
        L,W,R,Q=forward((a,b)),forward((c,e)),forward((6*a,6*b+1)),forward((6*c,6*e+1))
        assert L[i]==W[j] and R[k]==Q[l]
        checks+=i+j+k+l
        high+=int(6*c>=a and 6*e+1>=b)
    cover=[]
    for k in range(256):
        matches=[r for d,r,*_ in ROWS if k%2**d==r]
        assert len(matches)<=1
        if matches: cover.append(k)
    assert len(cover)==29
    assert checks==334 and high==17
    print('rays',len(ROWS),'uniform shortcut edges',checks,'upper gate above current parent on entire ray',high)
    print('covered index residues',len(cover),'/256:',cover)
    print('exact affine search and replay passed')
