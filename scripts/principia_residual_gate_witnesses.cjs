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

function requests(k){
  k=BigInt(k);
  const hits=[];
  for(let i=0;i<rays.length;i++){
    const [n,s,a,d]=rays[i];
    if(k<a||(k-a)%d!==0n)continue;
    const t=(k-a)/d, source=n+s*t;
    let x=source, drop=null;
    for(let h=1;h<=size(source);h++){
      x=T(x);
      if(x>0n&&x<source){drop={h,x:String(x)};break;}
    }
    hits.push({ray:i,t:String(t),source:String(source),drop});
  }
  return hits;
}
const isSparse=k=>requests(k).some(w=>w.drop===null);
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
  const cls=Number.isInteger(t)&&t>=0&&isSparse(10300+16384*t)&&isSparse(7725+12288*t);
  return {B:String(B),H,cap:String(cap),l,r,bl,br,al,ar,cls,residual:!extended&&!fullPair&&!cls};
}

function it(x,h){for(let i=0;i<h;i++)x=T(x);return x;}
const j=640,k=22+32*j,k0=2+3*j;
const large=requests(k),small=requests(k0);
assert.deepEqual(large,[{ray:0,t:'20501',source:'11809191',drop:{h:10,x:'8407130'}},{ray:1724,t:'0',source:'738075',drop:null}]);
assert.deepEqual(small,[{ray:0,t:'1921',source:'1107111',drop:{h:13,x:'886690'}}]);
assert(isSparse(k)&&!isSparse(k0)&&residual(k).residual);
const x=4525n+6561n*BigInt(j);
assert.equal(it(x,6),1773380n);assert.equal(it(x+1n,6),1773380n);
const witnesses=[{j:17587,a:20,b:20,z:507098n,ray:4413},{j:24391,a:22,b:22,z:527456n,ray:4447}];
for(const w of witnesses){
  const k=22+32*w.j, B=10n+144n*BigInt(k);
  assert(requests(k).some(r=>r.ray===w.ray&&r.drop===null));
  assert(residual(k).residual);
  assert.equal(it(B,w.a),w.z);assert.equal(it(9n*B-1n,w.b),w.z);
}
console.log(JSON.stringify({hash,counterexample:{j,k,k0,large,small,...residual(k)},gateFree:witnesses.map(w=>({...w,z:String(w.z),...residual(22+32*w.j)}))},null,2));
