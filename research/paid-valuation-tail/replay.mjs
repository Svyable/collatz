// Exact finite partition of an odd valuation chart, plus a paid tail.
const W=196609n;
const pow2=k=>1n<<BigInt(k);
const mod=(a,m)=>((a%m)+m)%m;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
function invert(a,m){
 let r=m,s=mod(a,m),u=0n,v=1n;
 while(s){const q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v];}
 if(r!==1n)throw Error("inverse");return mod(u,m);
}
function solve(a,b,m){
 const g=gcd(a,m);
 if(b%g)return null;
 const p=m/g;
 return {r:p===1n?0n:mod((b/g)*invert(a/g,p),p),p};
}
const ok=(b,m)=>{if(!b)throw Error(m);};
const paid=c=>W*c.x<=c.b&&W*c.dx<=c.db;
function cutoff(c){
 let L=1;
 while(W*(3n*c.x+1n)>pow2(L)*c.b||W*3n*c.dx>pow2(L)*c.db)L++;
 return L;
}
function child(c,L,isTail){
 const d=pow2(L),M=isTail?d:2n*d;
 const t=solve(3n*c.dx,(isTail?0n:d)-(3n*c.x+1n),M);
 if(!t)return null;
 const n=3n*(c.x+c.dx*t.r)+1n,s=3n*c.dx*t.p;
 ok(n%d===0n&&s%d===0n,"affine quotient");
 const y={b:c.b+c.db*t.r,db:c.db*t.p,x:n/d,dx:s/d,r:t.r,p:t.p,L,isTail};
 if(isTail)ok(paid(y),"tail was not paid");
 else ok(y.x%2n===1n&&y.dx%2n===0n,"exact valuation not odd");
 return y;
}
function split(c){
 ok(c.x>0n&&c.x%2n===1n&&c.dx%2n===0n&&c.b>0n&&c.db>0n,"chart");
 const L=cutoff(c),branches=[];
 for(let l=1;l<=L;l++){
  const y=child(c,l,l===L);if(y)branches.push(y);
 }
 return branches;
}
function T(x){return x%2n?(3n*x+1n)/2n:x/2n;}
function at(x,t){while(t-->0)x=T(x);return x;}
let tests=0;
function check(c,t,branches){
 const xs=branches.filter(y=>t>=y.r&&(t-y.r)%y.p===0n);
 ok(xs.length===1,"not a partition");
 const [y]=xs,q=(t-y.r)/y.p,b=c.b+c.db*t,x=c.x+c.dx*t;
 ok(y.b+y.db*q===b&&y.x+y.dx*q===at(x,y.L),"wrong affine node");
 if(y.isTail)ok(W*(y.x+y.dx*q)<=b,"point not paid");
 tests++;return [y,q];
}
const left={b:10n,db:144n,x:5n,dx:72n},right={b:10n,db:144n,x:89n,dx:1296n};
for(const c of [left,right]){const bs=split(c);for(let j=0;j<8192;j++)check(c,BigInt(j),bs);}
function path(initial,t){
 let c=initial,steps=0;
 for(let j=0;j<200;j++){
  if(paid(c))return {c,steps};
  const [p,q]=check(c,t,split(c));steps+=p.L;
  if(p.isTail)return {c:p,steps};
  c=p;t=q;
 }
 throw Error("no path within replay budget");
}
const ms=[path(left,2326n),path(right,2326n)];
ok((334954n-10n)/144n===2326n,"seed");
function intersect(a,b){
 const t=solve(a.db,b.b-a.b,b.db);
 if(!t)return null;
 return {b:a.b+a.db*t.r,d:a.db*t.p};
}
const meet=intersect(ms[0].c,ms[1].c);
ok(meet&& meet.b<=334954n && (334954n-meet.b)%meet.d===0n,"missing seed");
const f=ms.map(({c,steps})=>{
 ok(paid(c)&& (meet.b-c.b)%c.db===0n && meet.d%c.db===0n,"intersection payment");
 const m=c.x+c.dx*((meet.b-c.b)/c.db),ds=c.dx*(meet.d/c.db);
 return {steps,m,ds};
});
for(let j=0n;j<256n;j++) {
 const b=meet.b+meet.d*j;
 for(let i=0;i<2;i++){
  const {steps,m,ds}=f[i]; const x=i===0?b/2n:9n*b-1n;
  ok(at(x,steps)===m+ds*j&&W*(m+ds*j)<=b,"seed chart");
  tests++;
 }
}
let tailTests=0;
for(let j=0n;j<200n;j++){
 for(const c of [left,right]){
  const y=split(c).find(a=>a.isTail);
  if(y)for(const q of [j,j+2n**36n]){
   check(c,y.r+y.p*q,split(c));tailTests++;}
 }
 const x=5n+72n*j;
 if((3n*x+1n)%8n===0n)ok((54n*x-2n)%8n===4n,"both high valuations");
}
console.log(JSON.stringify({tests,tailTests,cutoffs:[cutoff(left),cutoff(right)],meet,f},(_k,v)=>typeof v==="bigint"?String(v):v));
