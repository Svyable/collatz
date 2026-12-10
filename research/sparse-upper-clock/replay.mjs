import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const path=process.argv[2];
if(!path)throw Error('usage: node replay.mjs /path/to/TriplingMersenneSupport.lean');
const input=readFileSync(path);
const hash=createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex');
if(hash!=='0108d682c73b9db1de9806e8955d80de09def9cc')throw Error('wrong source pin');
function decode(s){
const names=['sourceDeltas','sourceStrides','parentResiduals','indexStrides'];
const books=names.map(x=>{const a=s.indexOf('def '+x+' '),b=s.indexOf('\ndef ',a+1);return [...s.slice(a,b).matchAll(/#\[([^\]]*)\]/g)].map(m=>m[1]?m[1].split(',').map(x=>BigInt(x)):[]);});
const cb=s.slice(s.indexOf('def chunks'),s.indexOf('private def digit'));
const alp='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const rays=[[615n,576n,1n,1n],[12799n,6912n,948n,512n]];
for(const chunk of cb.matchAll(/\((\d+),(\d+),"([A-Za-z0-9_-]+)"\)/g)){
 let n=BigInt(chunk[2]),bits=[...chunk[3]].reverse().reduce((z,c)=>64n*z+BigInt(alp.indexOf(c)),0n);
 const sym=book=>{let p=0;for(const row of book){const q=2*p+Number(bits&1n);bits>>=1n;if(q<row.length)return row[q];p=q-row.length;}throw Error("symbol")};
 for(let i=0;i<Number(chunk[1]);i++){n+=sym(books[0]);const st=sym(books[1]),off=sym(books[2]),d=sym(books[3]);rays.push([n,st,d*n/st+off,d]);}
}
if(rays.length!==18822)throw Error("ray count");return rays;
}
const val=(x,p)=>{let r=0;while(x%p===0n){r++;x/=p;}return r;};
const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a};
const std=(x)=>x%2n?(3n*x+1n)/2n:x/2n;
function scan(rays){
 const counts=Array(20).fill(0),stables=[];
 for(const [i,[n,s,k,d]] of rays.entries()){
  const a=243n*k+17n,b=243n*d,v=val(a,2n),w=val(b,2n);
  for(let j=0;j<counts.length;j++)if(v>=Math.min(j,w))counts[j]++;
  if(v<w)continue;
  let z=n*b-s*a,D=b;const g=gcd(z,D);z/=g;D/=g;let N=z;
  if(D%2n===0n)throw Error('not integral 2-adic source');
  let e=0,E=0,word="";
  for(;e<1000;e++){
    if(N%2n===0n){N/=2n;word+="0";}else {N=(3n*N+D)/2n;E++;word+="1";}
    if(3n**BigInt(E)<2n**BigInt(e+1))break;
  }
  stables.push({i,n,s,k,d,z,D,clock:e+1,odds:E,word:word.slice(0,110)});
 }
 return {counts,num:stables.length,stables};
}
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){let r=m,s=mod(a,m),u=0n,v=1n;
 while(s){const q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v];}
 if(r!==1n)throw Error('inv');return mod(u,m);
}
function at(x,j){while(j-->0)x=std(x);return x}
function isolate(rays,scan){
 const ans=[];
 for(let r=16;r<=90;r++){
  const m=1n<<BigInt(r-2);const survivors=[];
  for(const a of scan.stables){const g=gcd(243n*a.d,m), p=m/g;
   const off=-243n*a.k-17n;
   if(off%g)throw Error("stable");
   const t=p===1n?0n:mod((off/g)*inv(243n*a.d/g,p),p);
   const n=a.n+a.s*t;
   if(a.clock>100||a.s*p%(1n<<BigInt(a.clock))||n.toString(2).length<a.clock||!(at(n,a.clock)<n))
     survivors.push(a.i);
  }
  if(survivors.length===3)return {r,survivors};
  ans.push([r,survivors.length]);
 }
 return ans;
}

function replay(rays){
 const o=scan(rays),iso=isolate(rays,o);
 if(o.num!==371||iso.r!==25||String(iso.survivors)!=="0,12172,13203")throw Error("unexpected isolation");
 let cases=0,checks=0;
 for(let q=0;q<12;q++){
  const e=34+162*q,n=2n**BigInt(e)-1n,n2=2n**BigInt(e-3)-1n;
  const [n0,s,k0,d]=rays[12172], [n1,s1,k1,d1]=rays[13203];
  const t=(n-n0)/s, u=(n2-n1)/s1;
  if(n!==n0+s*t||n2!==n1+s1*u||t<0n||u<0n)throw Error("source ray");
  const B=10n+144n*(k0+d*t);
  if(B!==10n+144n*(k1+d1*u)||27n*B+2n!==2n**BigInt(e+3))throw Error("parent ray");
  const row0=4n*B-1n;
  if(row0<615n||(row0-615n)%576n)throw Error("row zero request");
  for(const x of [n,n2,row0]){let z=x;for(let j=0;j<=x.toString(2).length;j++,z=std(z)){if(z<x)throw Error("source drops");checks++;}}
  let z=9n*B-1n;
  for(let j=0;j<=e+3;j++,z=std(z)){if(z<=B)throw Error("upper arm was paid");checks++;}
  cases++;
 }
 return {rayCount:rays.length,stableRays:o.num,depth:iso.r,onlyRows:iso.survivors,families:cases,trajectoryChecks:checks};
}

const rays=decode(input.toString('utf8'));
const digest=createHash('sha256').update(rays.map(r=>r.join('\t')+'\n').join('')).digest('hex');
if(digest!=='43684ded9aca61364c806e8d2e063adb014675841b922bb61547d91ecd30a1e5')throw Error('wrong decoded table');
console.log(JSON.stringify(replay(rays)));
