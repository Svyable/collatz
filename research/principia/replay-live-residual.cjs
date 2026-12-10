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
const subset=[...S.keys()].filter(k=>k%32===22).sort((a,b)=>a-b);
const pay=subset.filter(k=>S.has(2+3*((k-22)/32)));
const candidates=pay.filter(k=>meet((k-22)/32));
const rows=candidates.map(k=>({k,j:(k-22)/32,small:2+3*((k-22)/32),
  meeting:meet((k-22)/32),witness:S.get(k),smallWitness:S.get(2+3*((k-22)/32)),...residual(k)}));
const counts=[rays.length,total,live,S.size,subset.length,pay.length,candidates.length,rows.filter(x=>x.residual).length];
assert.deepEqual(counts,[18822,1260194,191819,163727,544,107,20,20]);
console.log(JSON.stringify({hash,counts,rows},null,2));

// Effective arbitrary-clock collapse, preserving the old synchronous replay.
function path(x,H){
  const a=[];
  for(let i=0;i<=H;i++){a.push(x);x=T(x)}
  return a;
}
function meeting(x,y,H){
  const a=path(x,H),b=path(y,H),m=new Map();
  for(let i=0;i<a.length;i++)if(!m.has(a[i]))m.set(a[i],i);
  let best=null;
  for(let j=0;j<b.length;j++)if(m.has(b[j])){
    const i=m.get(b[j]);
    if(!best||Math.max(i,j)<Math.max(best.i,best.j))best={i,j,z:String(b[j])};
  }
  return best;
}
const expanded=[];
for(const k of subset){
  const j=(k-22)/32,sm=2+3*j,B=10n+144n*BigInt(k),b=10n+144n*BigInt(sm),x=4525n+6561n*BigInt(j);
  const adj=meeting(x,x+1n,64),small=meeting(b,9n*b-1n,64),direct=meeting(B,9n*B-1n,64);
  const old=S.has(sm)&&!!meet(j);
  if((adj||direct)&&residual(k).residual)expanded.push({k,j,sm,sparse:S.has(sm),adj,small,direct,old});
}
const stats={};
for(const H of [16,24,32,48,64]){
  const at=m=>m&&Math.max(m.i,m.j)<=H;
  const direct=expanded.filter(r=>at(r.direct));
  const via=expanded.filter(r=>at(r.adj)&&(r.sparse||at(r.small)));
  const both=expanded.filter(r=>at(r.direct)||(at(r.adj)&&(r.sparse||at(r.small))));
  stats[H]={direct:direct.length,via:via.length,viaNonSparse:via.filter(r=>!r.sparse).length,
    union:both.length,newBeyond20:both.filter(r=>!r.old).length};
}
assert.deepEqual(stats,{
  16:{direct:0,via:20,viaNonSparse:0,union:20,newBeyond20:0},
  24:{direct:2,via:22,viaNonSparse:2,union:23,newBeyond20:3},
  32:{direct:6,via:24,viaNonSparse:3,union:28,newBeyond20:8},
  48:{direct:26,via:39,viaNonSparse:14,union:54,newBeyond20:34},
  64:{direct:48,via:53,viaNonSparse:24,union:79,newBeyond20:59}
});
const at64=m=>m&&Math.max(m.i,m.j)<=64;
console.log(JSON.stringify({stats,collapse64:expanded.filter(r=>at64(r.direct)||(at64(r.adj)&&(r.sparse||at64(r.small))))},null,2));

// Strict CrossPaid witness, outside BOTH the adjacent family and Collapse64.
const cb=9444682n,cc=7083514n,cu=9n*cb-1n,cv=9n*cc-1n;
assert.equal(cb,10n+144n*65588n);
assert.equal(cc,10n+144n*49191n);
assert(S.has(65588)&&S.has(49191)&&cc<cb);
assert.equal(65588%32,20);
assert(residual(65588).residual);
assert.equal(meeting(cb,cu,64),null);
assert.deepEqual(meeting(cb,cc,16),{i:6,j:4,z:'1328159'});
assert.deepEqual(meeting(cu,cv,16),{i:15,j:13,z:'1891070'});
console.log('CrossPaid strict witness:',{k:65588,earlier:49191,
  lower:meeting(cb,cc,16),upper:meeting(cu,cv,16)});
