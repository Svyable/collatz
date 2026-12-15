function search(D){
 let f=[0], out=[];
 for(let d=0;d<=D;d++){
  const m=2**d, next=[];
  for(const p of f)for(const r of d===0?[p]:[p,p+m/2]){
   let a=10+144*r,b=89+1296*r,da=144*m,db=1296*m, oa=0,ob=0, hit=false;
   for(let t=0;t<=d+4;t++){
    if(a===b&&da===db){out.push([d,r,t,a,da,oa,ob]);hit=true;break}
    if(t===d+4)break;
    if(a%2){a=(3*a+1)/2;da=3*da/2;oa++}else{a/=2;da/=2;}
    if(b%2){b=(3*b+1)/2;db=3*db/2;ob++}else{b/=2;db/=2;}
   }
   if(!hit)next.push(r);
  }
  f=next;
  if(d>=14&&out.length>=117)return {d,out,uncovered:f.length};
 }
 return {d:D,out,uncovered:f.length};
}
const a=search(16), assert=(x,m)=>{if(!x)throw Error(m)};
let steps=0;
function walk(a,b,t){
 const path=[[a,b]];
 for(let i=0;i<t;i++){
  assert(a%2n===0n,"constant parity");
  if(b%2n){a=3n*a/2n;b=(3n*b+1n)/2n;}
  else{a/=2n;b/=2n;}
  path.push([a,b]);steps++;
 }
 return path;
}
const hist={};
for(let i=0;i<a.out.length;i++){
 let [d,r,t,b,s]=a.out[i],m=2n**BigInt(d),j=BigInt(r);
 let x=walk(144n*m,10n+144n*j,t),y=walk(1296n*m,89n+1296n*j,t);
 assert(x[t][0]===y[t][0]&&x[t][1]===y[t][1]&&x[t][0]===BigInt(s)&&x[t][1]===BigInt(b),"affine equality");
 assert(!x.slice(0,t).some(([A,B],k)=>A===y[k][0]&&B===y[k][1]),"first equality");
 for(let j=0;j<i;j++){const [e,v]=a.out[j],q=2**Math.min(e,d);assert(r%q!==v%q,"disjoint median cells");}
 hist[t]=(hist[t]??0)+2**(16-d);
}
assert(a.out.length===123&&steps===4770&&65536-a.uncovered===259,"totals");
assert(a.out.filter(x=>x[0]<=14).length===17&&a.out.filter(x=>x[0]<=14).reduce((u,x)=>u+2**(14-x[0]),0)===30,"published depth-14 baseline");
console.log({bridges:a.out.length,additional:a.out.filter(x=>x[0]>14).length,covered:65536-a.uncovered,steps,hist});

