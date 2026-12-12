// Exhaustive exact certificate for short, expanding periodic source prefixes.
// Run: node research/profile-seam49-periodic/verify.mjs
const B0 = 316304407493768775318110218n;
const D = 470561093629261335377215488n;
const Y = 1055360282984253028750660537n;
const C = 3n ** 57n;
const PRICE = 196609n;
const HORIZON = 376;
const SHADOW = 308;
const MAX_PERIOD = 20;

function check(ok, message) {
  if (!ok) throw Error(message);
}
check(D === (1n << 68n)*1594323n && HORIZON === SHADOW + 68, "parent scaling");

function gcd(a,b) {
  if (a < 0n) a = -a;
  while (b !== 0n) [a,b] = [b,a%b];
  return a;
}
function normalize(n,d) {
  if (d < 0n) [n,d] = [-n,-d];
  const g = gcd(n,d);
  return [n/g,d/g];
}
function checkPeriod(n,d,word) {
  let x=n;
  for (const bit of word) {
    const odd = x%2n !== 0n;
    check(odd === (bit === '1'), "period has wrong parity");
    x=(odd ? 3n*x+d : x)/2n;
  }
  check(x===n,"period does not close");
}

function wallet(n,d,K) {
  let pow=1n, gain=1n, offset=0n;
  for (let i=0; i<=HORIZON; i++) {
    const slack=pow-PRICE*K*gain;
    if (slack>0n && PRICE*offset<=slack*pow) return i;
    if (n%2n !== 0n) {
      gain*=3n;
      offset=3n*offset+pow;
      n=(3n*n+d)/2n;
    } else n/=2n;
    pow*=2n;
  }
  return null;
}

const seen=new Set();
let words=0, distinct=0, maxLeft=0, maxRight=0;

function visit(word,pow,gain,offset) {
  if (word.length && gain>pow) {
    words++;
    const [n,d]=normalize(offset,pow-gain);
    check(d%2n===1n,"source denominator must be odd");
    checkPeriod(n,d,word);
    const key=n+"/"+d;
    if (!seen.has(key)) {
      seen.add(key); distinct++;
      const [b,e]=normalize((B0*C-D*Y)*d+D*n,C*d);
      const left=wallet(b,e,1n);
      const right=wallet(9n*b-e,e,9n);
      check(left!==null && right!==null, "unpaid residue "+word);
      maxLeft=Math.max(maxLeft,left);
      maxRight=Math.max(maxRight,right);
    }
  }
  if (word.length===MAX_PERIOD) return;
  visit(word+'0',2n*pow,gain,offset);
  visit(word+'1',2n*pow,3n*gain,3n*offset+pow);
}
visit('',1n,1n,0n);
check(words===303284 && distinct===302827 && maxLeft===338 && maxRight===376,
      "unexpected exact replay totals");
console.log({words, distinct, maxLeft, maxRight, shadowBits: SHADOW});
