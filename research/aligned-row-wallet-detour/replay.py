from fractions import Fraction

PRICE=196609
ROWS=((6148,563199,497664,1779990,1572864),
      (6150,729087,497664,2304278,1572864),
      (6152,894975,497664,2828566,1572864))

def T(x): return (3*x+1)//2 if x&1 else x//2

def walk(x,h):
    for _ in range(h): x=T(x)
    return x

def word(x,w):
    for a in w:
        assert (x&1)==(a=='O')
        x=T(x)
    return x

def live(x): return all(walk(x,h)>=x for h in range(x.bit_length()+1))

def first_paid(x,B,H):
    for i in range(H+1):
        if 0<x and PRICE*x<=B: return i,x
        x=T(x)
    return None

def bank(B,z):
    for d in range((B+1).bit_length()):
        for h in range((B+1).bit_length()):
            v,r=divmod((z<<d)+1,3**h)
            y=(v<<h)-1
            if r==0 and v>0 and 0<y and PRICE*y<=B: return True
    return False

def ancestor(B,U):
    H=B.bit_length(); count=0
    for y in range(1,B//PRICE+1):
        x=y
        for i in range(H+1):
            count+=1
            if x==U:return (y,i),count
            x=T(x)
    return None,count

M=3**34
c=323*pow(256,-1,M)%M
assert c%243==(8*(ROWS[0][1]+1))%243
assert 2*M<2**55 and 3**117>=2**172 and 3**120>=2**179
assert Fraction(256,9)*Fraction(2,3)**32 < Fraction(1,4096)
assert word(20,'EEOEEEOE')==1
for s in range(120,241):
    u=c*pow(2,-s,M)%M
    if not u&1: u+=M
    L=2**s*u
    n=L//8-1
    t,r=divmod(n-ROWS[0][1],ROWS[0][2]); assert r==0 and t>=0
    k=ROWS[0][3]+ROWS[0][4]*t
    B=10+144*k; U=9*B-1
    assert k%32==22 and 9*B==512*L-70
    assert word(B,'EOEEEEOEE')==L
    assert word(U,'OEOOEOEEE')==81*L-11
    assert word(81*L-11,'OEEEE')==walk(L-1,5)
    v,r=divmod(256*L-323,M); assert r==0 and v>0
    y=2**32*v-1
    x=walk(y,32)
    assert x==(256*L-332)//9
    assert word(x,'EEOEEEOE')==L-1
    assert walk(y,45)==walk(U,14)
    assert walk(B,9+s)==u and PRICE*max(y,u)<=B
    assert live(n)
    assert first_paid(B,B,B.bit_length()) is not None
    assert first_paid(U,B,B.bit_length()) is None
    # All independent clocks <= s-6, not just equal clocks.
    K=s-6
    def prefix(x,K):
        a=set()
        for _ in range(K+1): a.add(x);x=T(x)
        return a
    assert prefix(B,K).isdisjoint(prefix(U,K))
print('cofinal family regression: 121 valuations, all checks passed')

checks=0
for row,t,depth,point in [(ROWS[0],1,97,2188),(ROWS[1],0,118,1144),(ROWS[2],0,89,1945)]:
    i,n0,d,k0,e=row;n=n0+d*t;k=k0+e*t
    B=10+144*k;U=9*B-1;L=8*(n+1);H=B.bit_length();cap=B//PRICE
    assert live(n) and k%32==22 and 9*B==512*L-70
    assert word(B,'EOEEEEOEE')==L
    assert word(U,'OEOOEOEEE')==81*L-11
    assert word(81*L-11,'OEEEE')==walk(L-1,5)
    assert first_paid(B,B,H) is not None
    assert first_paid(U,B,H) is None and not bank(B,6*B-1)
    hit,count=ancestor(B,U);assert hit is None;checks+=count
    assert k<12374 or (k-12374)%19683!=0
    assert first_paid(U,B,depth)==(depth,point)
    assert first_paid(L-1,B,depth-9)==(depth-9,point)
    print(i,t,n,k,(k-22)//32,B,H,cap,first_paid(B,B,H),(depth,point),count)
print('affordable-source forward checks:',checks)
