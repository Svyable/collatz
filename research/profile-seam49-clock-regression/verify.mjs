
const j = 308629975698377437834025336651722655246678911992060638194053485694327601032092810597151296419642556913364209853520n;
const B0 = 316304407493768775318110218n;
const D = 470561093629261335377215488n;
const X0 = 444301389950094960117619839n;
const F = 2187n * (1n << 78n);
const Y = 1055360282984253028750660537n;
const C = 3n ** 57n;
const K = 196609n;
const pow2 = k => 1n << BigInt(k);
const bits = x => x.toString(2).length;
const T = x => x % 2n ? (3n * x + 1n) / 2n : x / 2n;
function need(ok, msg) { if (!ok) throw Error(msg); }
function affine(x, clocks, visit = () => {}) {
  let g = 1n, a = 0n, p = 1n;
  for (let i = 0; i <= clocks; ++i) {
    visit(i, x, g, a, p);
    if (i === clocks) break;
    if (x % 2n) { a = 3n * a + p; g *= 3n; }
    x = T(x); p *= 2n;
  }
  return { x, g, a, p };
}
function firstPay(x, b, max) {
  let first = null;
  affine(x, max, (i, n) => { if (first === null && n > 0n && K * n <= b) first = i; });
  return first;
}
function evenPositions(x, max) {
  const evens = [];
  affine(x, max, (i, n) => { if (i < max && n % 2n === 0n) evens.push(i); });
  return evens.join(",");
}
function bank(b) {
  const width = bits(b + 1n);
  for (let d = 0; d < width; ++d) {
    let q = ((6n * b - 1n) << BigInt(d)) + 1n;
    for (let h = 0; h < width; ++h) {
      const n = (q << BigInt(h)) - 1n;
      if (n > 0n && K * n <= b) return [d,h];
      if (q % 3n) break;
      q /= 3n;
    }
  }
  return null;
}
function payFloor(x, slopeUpper, clocks) {
  const {g,a,p} = affine(x, clocks);
  const slack = p-K*slopeUpper*g;
  need(slack>0n, "affine slope does not pay");
  return (K*a)/slack+1n;
}
function powmod(b,e,m) {
  let v=1n;
  while(e){if(e%2n)v=v*b%m;b=b*b%m;e/=2n;}
  return v;
}
// Find a discrete log modulo 3^305 by lifting its three possible extensions.
function liftLog(target) {
  let exponent=1n, period=2n, modulus=3n;
  need(target%3n===2n,"odd exponent required");
  for(let i=1;i<305;i++){
    modulus*=3n;
    const hit=[0n,1n,2n].filter(x=>powmod(2n,exponent+x*period,modulus)===target%modulus);
    need(hit.length===1,"log lift not unique");
    exponent+=hit[0]*period; period*=3n;
  }
  need(powmod(2n,period,modulus)===1n&&powmod(2n,exponent,modulus)===target%modulus,"progression pin");
  return { exponent, period };
}
need(D===1594323n*pow2(68),"parent scaling");
const b=B0+D*j, x=X0+F*j, s=Y+C*j;
const start=62348415n, sourceStride=35831808n, parentStart=44386714n, parentStride=25509168n;
need((b-parentStart)%parentStride===0n && x===start+sourceStride*((b-parentStart)/parentStride),"request mapping");
need(D%parentStride===0n && F===sourceStride*(D/parentStride),"request slope");
need((b-10n)%144n===0n && ((b-10n)/144n)%19683n===12996n,"class excluded");
need(affine(x,78).x===s && bits(b)===466 && bits(x)===467,"specimen");
need(evenPositions(s,370)==="1,30,106,251","four interruptions");
let drop=null;
affine(x,1566,(i,n)=>{if(drop===null&&n<x)drop=i;});
need(drop===1566,"sparse source descent");
need(firstPay(b,b,89)===89&&firstPay(9n*b-1n,b,481)===481&&bank(b)===null,"forward/bank specimen");
// Same 413 source parities on each larger lift in the explicit specimen's cylinder.
need(j<pow2(413)&&D*pow2(413)>=pow2(481),"one short member");
need(payFloor(b,1n,89)===3191992n&&payFloor(9n*b-1n,9n,481)===1413211n,"explicit cylinder affine floors");

const r=j%pow2(252), x0=X0+F*r;
const z=affine(x0,330,(_,__,g,___,p)=>need(g>=p,"dropping source slope"));
need(z.g===3n**298n&&x0<pow2(447)&&z.x<pow2(483),"prefix slope and size");
need((F*pow2(252)*z.g)/z.p===3n**305n,"source slope after clock 330");
need(affine(x0,78).x===Y+C*r,"clock-78 anchor");
const log=liftLog(z.x+1n);
need(log.period===2n*3n**304n,"log period");
const mod=pow2(600), reduce=n=>(n%mod+mod)%mod;
let inv=1n;
for(let k=1;k<600;k*=2)inv=reduce(inv*(2n-3n**305n*inv));
need(reduce(inv*3n**305n)===1n,"binary inverse");
const u=reduce((-1n-z.x)*inv)+mod,J=r+pow2(252)*u;
const large=B0+D*J, largeS=Y+C*J, R=9n*large-1n;
need(affine(X0+F*J,330).x===z.x+3n**305n*u,"lifted source anchor");
need(evenPositions(largeS,384)==="1,30,106,251","lifted four interruptions");
need(firstPay(large,large,89)===89&&firstPay(R,large,452)===452,"constructive later payments");
affine(R,438,(_,__,g,___,p)=>need(8n*K*g>p,"deadline could pay"));
need(payFloor(large,1n,89)===3191992n&&payFloor(R,9n,452)===3336474n,"infinite-family affine floors");
console.log(JSON.stringify({
  explicit:{bitBudget:bits(b),sourceBits:bits(x),sourceFirstDrop:drop,left:89,right:481,rightBank:"miss",rightInverse:"not certified"},
  sameExplicitCylinder:{otherLiftsPayBy:481},
  sparseContinuation:{positiveControlBits:bits(large),left:89,right:452,missesThrough:438,minL:1024,logVerified:true},
}));
