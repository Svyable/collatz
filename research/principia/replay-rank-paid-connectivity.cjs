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
const bound=100000n;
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

/* Partial graph search; arbitrary orbit edges and strictly earlier sparse
 * gate edges only. Do not infer disconnectedness in the infinite graph. */
assert.deepEqual([total,live,S.size],[123303,24157,20382]);
const keys=[...S.keys()].sort((a,b)=>a-b);
const B=k=>10+144*k;
function step(x){
  assert(Number.isSafeInteger(3*x+1),'unsafe integer');
  return x%2?(3*x+1)/2:x/2;
}
function meeting(x,y,N){
  const v=new Set();
  for(let a=0;a<=N;a++){v.add(x);x=step(x)}
  for(let b=0;b<=N;b++){if(v.has(y))return true;y=step(y)}
  return false;
}
function closed(k,root,N){
  if(k<root&&S.has(k))return true;
  if(meeting(B(k),9*B(k)-1,N))return true;
  if(k%32!==22)return false;
  const j=(k-22)/32;
  return meeting(4525+6561*j,4526+6561*j,N)&&closed(2+3*j,root,N);
}
function sweep(N){
  const map=new Map(),p=[],sz=[];
  function id(x){let i=map.get(x);if(i===undefined){i=p.length;map.set(x,i);p.push(i);sz.push(1)}return i}
  function find(i){while(p[i]!==i){p[i]=p[p[i]];i=p[i]}return i}
  function join(x,y){
    let a=find(id(x)),b=find(id(y));if(a===b)return;
    if(sz[a]<sz[b])[a,b]=[b,a];p[b]=a;sz[a]+=sz[b];
  }
  function orbit(x){for(let a=0;a<N;a++){const y=step(x);join(x,y);x=y}}
  let examined=0,graph=0,baseline=0;const extras=[];
  for(const k of keys){
    const b=B(k),u=9*b-1;orbit(b);orbit(u);
    if(k%32===22){
      examined++;const hit=find(id(b))===find(id(u)),old=closed(k,k,N);
      if(hit)graph++;if(old)baseline++;if(hit&&!old)extras.push(k);
    }
    // Only after testing the current root: strict paid rank, no self edge.
    join(b,u);
  }
  return {N,examined,graph,baseline,extras,nodes:p.length};
}
const results=[8,12,16].map(sweep);
assert.deepEqual(results,[
  {N:8,examined:41,graph:0,baseline:1,extras:[],nodes:365345},
  {N:12,examined:41,graph:0,baseline:1,extras:[],nodes:516090},
  {N:16,examined:41,graph:1,baseline:1,extras:[],nodes:650549}
]);
console.log(JSON.stringify({hash,total,live,sparse:S.size,results},null,2));
