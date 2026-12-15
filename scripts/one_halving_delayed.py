#!/usr/bin/env python3
"""Exact integer replay of parameterized delayed-contraction families."""
def T(x):
    return (3*x+1)//2 if x%2 else x//2

def step(x,n):
    for _ in range(n):
        x=T(x)
    return x

def family(r,a,k):
    l=r+k
    M=8**k*16**l
    m=M//2
    q=3**(r-1)
    c=(40*8**k*pow(7*9**k,-1,M))%M
    assert c%2==0
    w2=((c-6)//2*pow(3**a,-1,m))%m
    w3=(-pow(4**a,-1,q))%q
    w0=w2+m*((w3-w2)*pow(m,-1,q)%q)
    return w0,m*q

def replay(r,a,k,t):
    w0,period=family(r,a,k)
    w=w0+period*t
    q=3**(r-1)
    u=(4**a*w+1)//q
    n=2**r*u-1
    y=2*3**a*w+1
    assert w%2==u%2==1 and q*u==4**a*w+1
    assert (3**r*u-1)%4==2
    assert step(n,r+2*a-1)==y
    z=y
    for _ in range(k):
        assert z%64==59
        assert ((3*((z+1)//4)-1)%8)==4
        z=step(z,3)
    assert (7*z-5)%16**(r+k)==0
    x=z
    for _ in range(r+k):
        assert x%16==3
        x=step(x,4)
    assert 0<x<n
    assert 2*x<=2**r*u
    return w,u,n,y,z,x,period

if __name__=="__main__":
    count=0
    for r in range(2,13):
        for a in range(1,11):
            for k in range(1,13):
                for t in range(3):
                    replay(r,a,k,t)
                    count+=1
    assert replay(2,1,1,0)==(40223,53631,214523,241339,271507,48323,49152)
    print("exact integer replay passed:",count)
