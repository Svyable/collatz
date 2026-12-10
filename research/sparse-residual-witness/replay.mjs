// Pinned Principia sync 11eed2df36508618af4ec2a3df933af752e8d6d2.
const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
const B=(2n**37n-2n)/27n, W=196609n, U=9n*B-1n, Z=6n*B-1n, t=34520n;
const T=x=>x%2n?(3n*x+1n)/2n:x/2n, log2=x=>x.toString(2).length-1;
const k=(B-10n)/144n, H=log2(B)+1, C=B/W;
assert(10n+144n*k===B && k===1045n+1024n*t,"profile and row");
assert(k%19683n!==12374n,"not Class11");
const source=507903n+497664n*t;
assert(source===2n**34n-1n,"source");
for(let i=0,x=source;i<=log2(source)+1;i++,x=T(x)) assert(x>=source,"row survives");
let minLo=B,minHi=U;
for(let i=0,x=B,y=U;i<=H;i++,x=T(x),y=T(y)){
 minLo=x<minLo?x:minLo;minHi=y<minHi?y:minHi;
}
assert(W*minHi>B && W*minLo>B,"no forward payment");
assert(3n**BigInt(H)*(C+1n)<2n**BigInt(H)*(Z+1n),"growth ceiling");
let visits=0;
for(let y=1n;y<=C;y++) for(let i=0,x=y;i<=H;i++,x=T(x)){
 assert(x<Z,"exhaustive affordable-ancestor cross-check");visits++;
}
let bankChecks=0;
for(let d=0;d<=log2(B+1n);d++)for(let h=0;h<=log2(B+1n);h++){
 const a=2n**BigInt(d)*Z+1n,p=3n**BigInt(h);
 assert(a%p!==0n||2n**BigInt(h)*(a/p)-1n>C||2n**BigInt(h)*(a/p)===1n,"upper bank");
 bankChecks++;
}
console.log(JSON.stringify({B:String(B),k:String(k),H,maxAffordable:String(C),minLo:String(minLo),minHi:String(minHi),class11Residue:String(k%19683n),visits,bankChecks}));

