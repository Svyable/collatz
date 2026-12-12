def T(x):return x//2 if x%2==0 else (3*x+1)//2
def I(x,k):
    for _ in range(k):x=T(x)
    return x
checks=0
for r in range(2,11):
    b,p=3**(r+1),2**(r+2)
    residue=2**r*(1 if r%2==0 else 3)-1
    n0=b*(residue*pow(b,-1,p)%p)
    for q in range(50):
        n=n0+b*p*q
        assert n%b==0 and n%p==residue
        assert I(n,r+2)==I((n-1)//2,r+1)
        y=n
        for i in range(r+2):
            layer={y}
            for j in range(r+2):
                assert min(layer)>=n
                checks+=len(layer)
                layer={2*x for x in layer}|{(2*x-1)//3 for x in layer if x%3==2}
            y=T(y)
print(f'{checks} inverse layer states, 450 exact-depth samples')
