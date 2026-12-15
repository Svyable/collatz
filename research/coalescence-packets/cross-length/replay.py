from functools import lru_cache
@lru_cache(None)
def minimum(y,t,extra):
    if t==0:return y
    ans=None
    for a in range(2*3**(t-1)+extra):
        z=y<<a
        if z%3!=2:continue
        x=minimum((2*z-1)//3,t-1,extra)
        if x is not None and (ans is None or x<ans):ans=x
    return ans

def T(x):return x//2 if x%2==0 else (3*x+1)//2
def iterate(n,k):
    for _ in range(k):n=T(n)
    return n

for y in range(1,301):
    for t in range(4):
        assert minimum(y,t,0)==minimum(y,t,4)
for q in range(10000):
    n=5695+11664*q
    m=3999+8192*q
    assert n%9==7
    assert 0<m<n<iterate(n,4)==iterate(m,13)==28835+59049*q
print("1200 envelope cross-checks; 10000 exact cylinder samples")
