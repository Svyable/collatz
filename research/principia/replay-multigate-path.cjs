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
const bound=6580n;
const S=new Map();let total=0,live=0;
for(let i=0;i<rays.length;i++){
  const [n,s,k,d]=rays[i];
  for(let t=0n;k+d*t<=bound;t++){
    total++;let src=n+s*t,x=src,ok=true;
    for(let h=0;h<size(src);h++){x=T(x);if(x>0n&&x<src){ok=false;break}}
    if(ok){live++;const K=Number(k+d*t);if(!S.has(K))S.set(K,{ray:i,t:String(t),source:String(src)})}
  }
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


const B=k=>10n+144n*BigInt(k);
const k=6580,x=B(k),y=9n*x-1n;
const rows=[[947530,640313,18,0,640313],[640313,71146,"G",71146],[71146,53290,21,19,6014],[53290,6569,8,24,1874],[6569,730,"G",730],[730,442,4,16,137],[442,7354,4,16,83],[7354,66185,"G",7354],[66185,29818,17,0,29818],[29818,15130,24,4,2837],[15130,11962,11,17,200],[11962,10522,21,24,38],[10522,236890,10,24,278],[236890,315802,17,19,3953],[315802,665434,15,24,21080],[665434,8527769,22,13,84320]];
function iterate(x,h){for(let i=0;i<h;i++)x=T(x);return x}
let cur=x,gates=[];
for(const [a,b,h,j,z] of rows){
  assert.equal(cur,BigInt(a));
  if(h==="G"){
    const c=BigInt(j),index=Number((c-10n)/144n);
    assert(c<x&&S.has(index));
    assert((BigInt(a)===c&&BigInt(b)===9n*c-1n)||(BigInt(b)===c&&BigInt(a)===9n*c-1n));
    gates.push(index);
  }else{
    assert(h<=24&&j<=24);
    assert.equal(iterate(BigInt(a),h),BigInt(z));
    assert.equal(iterate(BigInt(b),j),BigInt(z));
  }
  cur=BigInt(b);
}
assert.equal(cur,y);assert.deepEqual(gates,[494,5,51]);
assert(S.has(k));assert.notEqual(k%32,22);
function orbit(x,N){const s=new Set();for(let i=0;i<=N;i++){s.add(x);x=T(x)}return s}
function hit(s,x,N){for(let i=0;i<=N;i++){if(s.has(x))return true;x=T(x)}return false}
const left=orbit(x,64),right=orbit(y,64);
assert(!hit(left,y,64));
let earlier=0;
for(const c of S.keys()){
  if(c>=k)continue;earlier++;const z=B(c);
  assert(!(hit(left,z,64)&&hit(right,9n*z-1n,64)),"single CrossPaid64 exists");
}
const flags=residual(k);assert(flags.residual);
console.log(JSON.stringify({hash,total,live,sparse:S.size,earlier,k,root:S.get(k),gates:gates.map(c=>[c,S.get(c)]),flags,edges:rows.length},null,2));
