from collections import Counter
def T(x):return x//2 if x%2==0 else (3*x+1)//2
def I(x,k):
    for _ in range(k):x=T(x)
    return x
C=Counter()
certificate=False
for r in range(2,7):
    u=3 if r%2==0 else 1
    n,b=2**r*u-1,2**(r+2)
    p,ps=(3**(r+1)*u-1)//4,3**(r+1)
    for k in range(1,6):
        a0,a=(2*4**k*p-1)//3,2*4**k*ps//3
        stack=[(a0,a,n,b,"",0,0)]
        while stack:
            x,a,n0,ns,w,j,e=stack.pop()
            if 0<x<n0 and a<ns and n0%3!=2 and ns%3==0:
                C[r,k,e]+=1
                if (r,k,w,n0,ns,x,a)==(2,4,"OE"+"O"*15,48614395,76527504,42631167,67108864):
                    certificate=True
                continue
            if x>=0 and e<2:stack.append((2*x,2*a,n0,ns,w+"E",j,e+1))
            if j==18:continue
            if a%3==0:
                if x%3==2:stack.append(((2*x-1)//3,2*a//3,n0,ns,w+"O",j+1,e))
            else:
                for t in range(3):
                    if (x+a*t)%3==2:
                        stack.append(((2*(x+a*t)-1)//3,2*a,n0+ns*t,3*ns,w+"O",j+1,e))
assert certificate
assert sum(C.values())==41
for q in range(1000):
    m=42631167+67108864*q;n=48614395+76527504*q
    assert 0<m<n<I(n,4)==I(m,26)==82036793+129140163*q
print('41 bounded affine rows; 1000 exact witness replays')
