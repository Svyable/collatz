from fractions import Fraction as Q
from math import comb
def T(n):return (3*n+1)//2 if n%2 else n//2
def F(n):return (3*n+1)/2

paths=0
for r in range(1,8):
    for c in range(0,6):
        for j in range(1,7,2):
            # n ≡ -1 (mod 2^r), 3^c | n
            n=3**c*((-pow(3**c,-1,2**r))%2**r+j*2**r)
            y=n
            for _ in range(r):
                assert y%2
                y=T(y)
            stack=[(y,Q(3,2)**r-1,0,0)]
            while stack:
                z,g,i,t=stack.pop()
                A=Q(2)**(i-r)*Q(3)**(r-t)
                assert z-g==A*n
                assert g>=0 and g+1<=A and z>=n
                if i>=r:assert g.denominator==1
                paths+=1
                if i==20:continue
                stack.append((2*z,2*g,i+1,t))
                if z%3==2 and t<r+c:
                    stack.append(((2*z-1)//3,(2*g-1)/3,i+1,t+1))
for q in range(5000):
    n=15+64*q;m=7+32*q
    for _ in range(6):n=T(n)
    for _ in range(5):m=T(m)
    assert n==m==20+81*q>15+64*q
print(f'{paths} guarded shadow path prefixes; 5000 two-halving samples')
