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

function survives(n) {
  let x=n;
  for(let i=0;i<=size(n);i++){
    if(x>0n&&x<n)return false;
    x=T(x);
  }
  return true;
}
// Parent coefficients in decoded TSV are profile indices, not physical parents.
// 10+144*(a+d*t)>=10+144*k iff a+d*t>=k.
function blockers(k,N) {
  const out=[]; let checked=0;
  for(let i=0;i<rays.length;i++){
    const [n,s,a,d]=rays[i];
    assert(s>0n&&d>0n);
    const lo=k>a?(k-a+d-1n)/d:0n;
    if(N<n)continue;
    const hi=(N-n)/s;
    for(let t=lo;t<=hi;t++){
      const x=n+s*t;
      if(x<=1n)continue;
      checked++;
      if(survives(x))out.push({row:i,t:String(t),source:String(x),parent:String(10n+144n*(a+d*t))});
    }
  }
  return {checked,blockers:out};
}
function it(x,n){for(let i=0;i<n;i++)x=T(x);return x;}
function firstRep(x,N){for(let i=0;i<=128;i++){if(x>0n&&x<=N)return {depth:i,point:String(x)};x=T(x);}return null;}
const rows=[
  {j:640n,N:53358n,row:58,t:'0',left:0,right:27},
  {j:2800n,N:230910n,row:56,t:'4',left:0,right:43},
  {j:17587n,N:497822n,row:5667,t:'0',left:12,right:27},
  {j:24391n,N:497822n,row:5667,t:'0',left:14,right:12}
];
for(const {j,N,row,t,left,right} of rows){
  const k=22n+32n*j, B=10n+144n*k;
  const clear=blockers(k,N), next=blockers(k,N+1n);
  assert.equal(clear.blockers.length,0);
  assert(next.blockers.some(b=>b.row===row&&b.t===t&&b.source===String(N+1n)));
  const L=firstRep(56n+81n*j,N), R=firstRep(4526n+6561n*j,N);
  assert.equal(L.depth,left);assert.equal(R.depth,right);
  if(j===640n){
    assert.equal(it(4525n+6561n*j,6),1773380n);
    assert.equal(it(4526n+6561n*j,6),1773380n);
  }
  console.log(JSON.stringify({j:String(j),B:String(B),N:String(N),coarse:String(B/196609n),clear,next,L,R}));
}
