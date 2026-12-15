// Node 20+, no packages. Input: immutable upstream TriplingMersenneSupport.lean.
const fs=require('node:fs'), crypto=require('node:crypto');
const c=fs.readFileSync(process.argv[2],'utf8');
const assert=require('node:assert/strict');
const names=['sourceDeltas','sourceStrides','parentResiduals','indexStrides'];
const books=names.map(n=>{
  const start=c.indexOf('def '+n+' ');
  assert(start>=0);
  return [...c.slice(start,c.indexOf('\ndef ',start+1)).matchAll(/#\[([^\]]*)\]/g)]
    .map(x=>x[1]?x[1].split(',').map(BigInt):[]);
});
const chunks=[...c.slice(c.indexOf('def chunks'),c.indexOf('private def digit'))
  .matchAll(/\((\d+),(\d+),"([A-Za-z0-9_-]+)"\)/g)];
const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const rays=[[615n,576n,1n,1n],[12799n,6912n,948n,512n]];
for(const [,cnt,prev,str] of chunks){
  let n=BigInt(prev),bits=0n;
  for(let i=str.length-1;i>=0;i--) bits=bits*64n+BigInt(alphabet.indexOf(str[i]));
  function symbol(book){
    let p=0;
    for(const row of book){
      const q=2*p+Number(bits&1n);
      bits>>=1n;
      if(q<row.length)return row[q];
      p=q-row.length;
    }
    throw Error('invalid Huffman symbol');
  }
  for(let i=0;i<Number(cnt);i++){
    n+=symbol(books[0]);
    const s=symbol(books[1]),off=symbol(books[2]),d=symbol(books[3]),k=d*n/s+off;
    assert(n>=0n&&k>=0n&&s>0n&&d>0n);
    rays.push([n,s,k,d]);
  }
}
assert.equal(rays.length,18822);
const hash=crypto.createHash('sha256').update(rays.map(r=>r.join('\t')+'\n').join('')).digest('hex');
assert.equal(hash,'43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5');
const T=x=>x&1n?(3n*x+1n)/2n:x/2n, size=x=>x.toString(2).length;
const bound=1000000n;
let total=0,live=0;
const S=new Map();
for(let i=0;i<rays.length;i++){
  const [n,s,k,d]=rays[i];
  for(let j=0n;k+d*j<=bound;j++){
    total++;
    let src=n+s*j,x=src,ok=true;
    for(let h=0;h<size(src);h++){
      x=T(x);
      if(x>0n&&x<src){ok=false;break}
    }
    if(ok){
      live++;
      const K=Number(k+d*j);
      if(!S.has(K))S.set(K,{ray:i,t:String(j),source:String(src)});
    }
  }
}
function meet(j){
  let x=4525n+6561n*BigInt(j),y=x+1n;
  for(let i=1;i<=16;i++){
    x=T(x);y=T(y);
    if(x===y)return {depth:i,point:String(x)};
  }
  return null;
}
function residual(k){
  const B=10n+144n*BigInt(k),U=9n*B-1n,H=size(B),cap=B/196609n;
  function fwd(x){
    for(let h=0;h<=H;h++){if(x>0n&&x<=cap)return true;x=T(x)}
    return false;
  }
  function bank(z){
    const max=size(B+1n)-1;
    for(let d=0;d<=max;d++){
      const a=(z<<BigInt(d))+1n;
      let p=1n;
      for(let h=0;h<=max;h++,p*=3n){
        if(a%p===0n){
          const u=a/p,y=(u<<BigInt(h))-1n;
          if(u>0n&&y>0n&&y<=cap)return true;
        }
      }
    }
    return false;
  }
  function search(x){
    let cur=new Set([x]);
    for(let i=0;i<=H;i++){
      const next=new Set();
      for(const a of cur){
        if(a>0n&&a<=cap)return true;
        if(i===H)continue;
        next.add(2n*a);
        if(a%3n===2n)next.add((2n*a-1n)/3n);
      }
      cur=next;
    }
    return false;
  }
  const l=fwd(B),r=fwd(U),bl=bank(B),br=bank(6n*B-1n),al=search(B),ar=search(U);
  // pairSearch's shorter clock is subsumed by fullPair. shortAncestor
  // in extended equals search at this full clock by reverse_search_eq.
  const improved=(l||bl)&&(r||br),extended=improved||(l&&ar),fullPair=al&&ar;
  const t=(k-12374)/19683;
  const cls=Number.isInteger(t)&&t>=0&&S.has(10300+16384*t)&&S.has(7725+12288*t);
  return {B:String(B),H,cap:String(cap),l,r,bl,br,al,ar,cls,residual:!extended&&!fullPair&&!cls};
}

/* Finite diagnostic for the new gate closure: a single unpaid adjacent
 * gate discharged by direct meeting, excluding roots already directly
 * covered at the SAME clock bound. This is not a Lean membership proof. */
function meetWithin(x,y,N){
  const v=new Map();
  for(let a=0;a<=N;a++){if(!v.has(x))v.set(x,a);x=T(x)}
  for(let b=0;b<=N;b++){if(v.has(y))return {a:v.get(y),b,point:String(y)};y=T(y)}
  return null;
}
const B=k=>10n+144n*BigInt(k);
const direct=(k,N)=>meetWithin(B(k),9n*B(k)-1n,N);
const adjacent=(j,N)=>meetWithin(4525n+6561n*BigInt(j),4526n+6561n*BigInt(j),N);
const subset=[...S.keys()].filter(k=>k%32===22).sort((a,b)=>a-b);
assert.deepEqual([total,live,S.size,subset.length],[1260194,191819,163727,544]);
const out=[];
for(const N of [8,16,24,32]){
  const rows=[];let directCount=0,paidCount=0;
  for(const k of subset){
    const j=(k-22)/32,small=2+3*j,dm=direct(k,N),am=adjacent(j,N);
    if(dm)directCount++;
    if(am&&S.has(small))paidCount++;
    if(!dm&&am&&!S.has(small)){
      const sm=direct(small,N);
      if(sm)rows.push({k,j,small,am,sm,witness:S.get(k),...residual(k)});
    }
  }
  out.push({N,directCount,paidCount,newCount:rows.length,rows});
}
assert.deepEqual(out.map(x=>[x.N,x.directCount,x.paidCount,x.newCount]),
  [[8,0,13,0],[16,0,20,0],[24,2,20,1],[32,6,21,1]]);
assert.deepEqual(out[2].rows.map(x=>[x.k,x.j,x.small,x.residual,x.am.a,x.am.b,x.sm.a,x.sm.b]),
  [[587830,18369,55109,true,6,6,24,24]]);
assert.deepEqual(out[3].rows.map(x=>[x.k,x.j,x.small,x.residual,x.am.a,x.am.b,x.sm.a,x.sm.b]),
  [[593910,18559,55679,true,3,3,29,29]]);
console.log(JSON.stringify({hash,subset:subset.length,out},null,2));
