from fractions import Fraction as F
def T(x):return x//2 if x%2==0 else (3*x+1)//2
def I(x,k):
    for _ in range(k):x=T(x)
    return x
def crt(r,a,K,J):
    M=8**K*16**J
    c=40*8**K*pow(7*9**K,-1,M)%M
    d=M//2;p=3**(r-1)
    w0=((c-6)//2)*pow(3**a,-1,d)%d
    w1=(-pow(4**a,-1,p))%p
    return (w0+d*((w1-w0)*pow(d,-1,p)%p),d*p)
def slope(r,a,K,J):
    return F(3**(a+r-1+2*(K+J)),2**(2*a+r-1+3*K+4*J))
count=0
for r in range(2,9):
    for a in range(1,7):
        for K in range(1,18):
            J=next(j for j in range(1,r+K+1) if slope(r,a,K,j)<1)
            for j in set((J,max(1,J-1))):
                w0,M=crt(r,a,K,j)
                for w in [w0,w0+M,w0+9*M]:
                    assert w>0 and w%2==1
                    u,rem=divmod(4**a*w+1,3**(r-1));assert rem==0
                    n=2**r*u-1;y=2*3**a*w+1
                    assert I(n,r+2*a-1)==y
                    for _ in range(K):
                        assert y%64==59
                        yy=I(y,3);assert 8*yy==9*y+5;y=yy
                    for _ in range(j):
                        assert y%16==3
                        yy=I(y,4);assert 16*yy==9*y+5;y=yy
                    A=slope(r,a,K,j);b=F(y)-A*n
                    assert b>0
                    assert (y<n)==(A<1 and n>b/(1-A))
                    count+=1
assert crt(2,1,1,1)==(95,192)
assert slope(2,1,1000,204)>1>slope(2,1,1000,205)
print(f'{count} exact CRT threshold replays; the 1000-exit minimum is 205')
