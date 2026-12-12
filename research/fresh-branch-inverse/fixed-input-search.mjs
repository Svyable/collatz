// Exact fixed-input search; all integer arithmetic is BigInt.
const lt=(x,n,t)=>(x+1n)*2n**BigInt(t)<=n*3n**BigInt(t);
function seeds(n,p,t){
  const out=[];
  for(let k=1,x=4n*p;;k++,x*=4n){
    const q=(2n*x-1n)/3n;
    if(!lt(q,n,t)) break;
    out.push({x:q,k,word:[]});
  }
  return out;
}
function layer(x,n,t,visit){
  for(let j=0,y=x;lt(y,n,t);j++,y*=2n){
    if(y%3n!==2n)continue;
    visit((2n*y-1n)/3n,j);
  }
}
function solve(n,p,t,prune=true,oneRun=false){
  let states=seeds(n,p,t);
  for(let r=t;r>0;r--){
    const next=new Map(), rest=[];
    for(const s of states){
      layer(s.x,n,r,(x,j)=>{
        if(oneRun&&r!==t&&j!==0)return;
        if(!lt(x,n,r-1))return;
        const o={x,k:s.k,word:[...s.word,j]};
        if(!prune){rest.push(o);return;}
        const key=x%3n**BigInt(r-1);
        if(!next.has(key)||x<next.get(key).x)next.set(key,o);
      });
    }
    states=prune?[...next.values()]:rest;
  }
  return states.reduce((a,s)=>s.x<n&&(!a||s.x<a.x)?s:a,null);
}
function T(x){return x%2n?(3n*x+1n)/2n:x/2n;}
function at(x,t){for(let i=0;i<t;i++)x=T(x);return x;}
function read(n){
  let v=n+1n,r=0;
  while(v%2n===0n){r++;v/=2n;}
  const e=3n**BigInt(r)*v-1n;
  if(r<2||e%4n!==2n)return null;
  return {r,p:(3n*(e/2n)+1n)/2n};
}
function verify(n,v,t,o){
  const d=2*o.k+1+t+o.word.reduce((a,b)=>a+b,0);
  if(!(o.x>0n&&o.x<n&&at(n,v.r+2)===v.p&&at(o.x,d)===v.p))throw Error("bad certificate");
}
function run(limit=5001){
  let live=0,controls=0,twin=0,win=0,none=0;
  let first=null, firstBeyond=null, firstNone=null;
  for(let i=3;i<limit;i+=2){
    const n=BigInt(i),v=read(n);if(!v)continue;live++;
    let found=null,one=false,only=null;
    for(let t=0;t<=10;t++){
      const o=solve(n,v.p,t),a=solve(n,v.p,t,true,true);
      if(i<101){const slow=solve(n,v.p,t,false);if((slow?.x??null)!==(o?.x??null))throw Error("crosscheck");controls++;}
      if(o){verify(n,v,t,o);if(!found)found={n,...v,t,...o};}
      if(a){verify(n,v,t,a);one=true;if(!only)only={n,...v,t,...a};}
    }
    if(found){win++;if(!first)first=found;if(!one){twin++;if(!firstBeyond)firstBeyond=found;}}
    else{none++;if(!firstNone)firstNone={n,...v};}
  }
  return {live,controls,win,oneRun:win-twin,extra:twin,none,first,firstBeyond,firstNone};
}
const stringify=x=>JSON.stringify(x,(k,v)=>typeof v==="bigint"?String(v):v);

const summary=run();
if(summary.live!==625||summary.controls!==121||summary.win!==86||
   summary.oneRun!==68||summary.extra!==18||summary.none!==539)
  throw Error("unexpected census");
function affine(a,b,k){
  for(let i=0;i<k;i++){
    if(b%2n)throw Error("parity depends on parameter");
    if(a%2n){a=(3n*a+1n)/2n;b=3n*b/2n;}
    else{a/=2n;b/=2n;}
  }
  return [a,b];
}
const a=affine(239n,46656n,6), b=affine(167n,32768n,15);
if(String(a)!=="911,177147"||String(a)!==String(b))throw Error("wrong affine meeting");
console.log(stringify(summary));
