
const PRICE = 196609n;
const B0 = 316304407493768775318110218n;
const D = 470561093629261335377215488n;
const Y = 1055360282984253028750660537n;
const C = 3n ** 57n;
const SHIFT = 68;
const CLOCK = 438;
const SHADOW = CLOCK - SHIFT;
const MIN_PARENT = 1n << BigInt(CLOCK);
const MAX_EVENS = 3;

function requireCheck(ok, msg) {
  if (!ok) throw Error(msg);
}
requireCheck(D === (1n << BigInt(SHIFT)) * 1594323n, "parent scaling");

function wallet(n, d, K) {
  let q = 1n, g = 1n, a = 0n;
  for (let clock = 0; clock <= CLOCK; clock++) {
    const slack = q - PRICE * K * g;
    if (slack > 0n && PRICE * a < slack * MIN_PARENT) return clock;
    if (n % 2n !== 0n) {
      n = (3n * n + d) / 2n;
      a = 3n * a + q;
      g *= 3n;
    } else {
      n /= 2n;
    }
    q *= 2n;
  }
  return null;
}

// Follow the pinned source word independently on its rational anchor.
function checkAnchor(n, d, word) {
  requireCheck(d % 2n === 1n, "even source denominator");
  for (const bit of word) {
    requireCheck((n % 2n !== 0n) === (bit === "1"), "source parity mismatch");
    n = (bit === "1" ? 3n * n + d : n) / 2n;
  }
  requireCheck(n === -d, "source anchor did not reach -1");
}

const rows = [];
let control;
function verify(word, q, g, a, evens) {
  // For the affine word map (g*s+a)/q, this is the preimage of -1.
  const n = -q - a, d = g;
  checkAnchor(n, d, word);
  const b = (B0 * C - D * Y) * d + D * n, e = C * d;
  const left = wallet(b, e, 1n);
  const right = wallet(9n * b - e, e, 9n);
  requireCheck(left !== null && right !== null, "unpaid anchor: " + word);
  const need = Math.max(0, left - SHIFT, right - SHIFT);
  requireCheck(need <= SHADOW, "shadow exceeds theorem bound");
  if (right === CLOCK) control = {n, d, word};
  const row = rows[evens] ??= [0, 0, 0, 0];
  row[0]++;
  row[1] = Math.max(row[1], word.length);
  row[2] = Math.max(row[2], left);
  row[3] = Math.max(row[3], right);
  if (evens === MAX_EVENS) return;
  // Before 'need', the only way to leave the anchor cylinder is a first even.
  for (let i = word.length; i < need; i++) {
    verify(word + "0", 2n * q, g, a, evens + 1);
    word += "1";
    a = 3n * a + q;
    g *= 3n;
    q *= 2n;
  }
}
verify("", 1n, 1n, 0n, 0);
requireCheck(JSON.stringify(rows) === JSON.stringify([
  [1, 0, 91, 108], [40, 40, 151, 173], [1132, 105, 257, 281],
  [30207, 213, 414, 438],
]), "unexpected anchor totals");
console.log(JSON.stringify({
  columns: ["anchors", "longestPrefix", "maxLeftClock", "maxRightClock"],
  rows, shadow: SHADOW,
}));

function directWallet(n, B) {
  for (let i = 0; i <= CLOCK; i++) {
    if (PRICE * n < B) return i;
    n = n % 2n ? (3n * n + 1n)/2n : n/2n;
  }
  return null;
}
const M = 1n << BigInt(SHADOW);
const mod = a => (a%M+M)%M;
function inverse(a) {
  let q = 1n;
  for (let bits = 1; bits < SHADOW; bits *= 2) q = mod(q * (2n - a * q));
  requireCheck(mod(a*q) === 1n, "inverse failure");
  return q;
}
requireCheck(control !== undefined, "missing depth-limit control");
const J = mod((control.n-control.d*Y)*inverse(control.d*C)) + 128n*M;
const B = B0 + D*J;
let s=Y+C*J, evens=[];
for(let i=0;i<SHADOW;i++) {
  if(s%2n===0n) {evens.push(i);s/=2n;} else s=(3n*s+1n)/2n;
}
const l=directWallet(B,B),r=directWallet(9n*B-1n,B);
requireCheck(B >= MIN_PARENT && evens.length===3 && l!==null && r!==null,"failed positive lift");
console.log(JSON.stringify({parentBits:B.toString(2).length, evenPositions:evens, left:l, right:r}));
