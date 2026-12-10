// Arithmetic replay for kill ledger jobs 1,16,81. Node 18+ (BigInt). No packages.
const T = (x) => (x % 2n ? (3n * x + 1n) / 2n : x / 2n);
const at = (x, t) => { for (let i = 0; i < t; i++) x = T(x); return x; };
const lt = (x, n, t) => (x + 1n) * 2n ** BigInt(t) <= n * 3n ** BigInt(t);
function read(n) {
  let v = n + 1n, r = 0; while (v % 2n === 0n) { r++; v /= 2n; }
  const e = 3n ** BigInt(r) * v - 1n;
  if (r < 2 || e % 4n !== 2n) return null;
  return { r, p: (3n * (e / 2n) + 1n) / 2n, u: v, h: (e / 2n) };
}
function seeds(n, p, t) {
  const out = [];
  for (let k = 1, x = 4n * p; ; k++, x *= 4n) {
    const q = (2n * x - 1n) / 3n;
    if (!lt(q, n, t)) break;
    out.push({ x: q, k, word: [] });
  }
  return out;
}
function layer(x, n, t, visit) {
  for (let j = 0, y = x; lt(y, n, t); j++, y *= 2n) {
    if (y % 3n !== 2n) continue;
    visit((2n * y - 1n) / 3n, j);
  }
}
function solve(n, p, t) {
  let states = seeds(n, p, t);
  for (let r = t; r > 0; r--) {
    const next = new Map();
    for (const s of states) {
      layer(s.x, n, r, (x, j) => {
        if (!lt(x, n, r - 1)) return;
        const o = { x, k: s.k, word: [...s.word, j] };
        const key = x % 3n ** BigInt(r - 1);
        if (!next.has(key) || x < next.get(key).x) next.set(key, o);
      });
    }
    states = [...next.values()];
  }
  return states.reduce((a, s) => (s.x < n && (!a || s.x < a.x) ? s : a), null);
}

// Job 1: pinned-u quantifier swap / smallest no-witness candidates.
const pinned = [7n, 11n, 27n];
const job1 = pinned.map((n) => {
  const v = read(n);
  let found = null;
  for (let t = 0; t <= 16; t++) { const o = solve(n, v.p, t); if (o) { found = { t, ...o }; break; } }
  return { n: String(n), r: v.r, u: String(v.u), p: String(v.p), witness_t_le_16: found ? { t: found.t, m: String(found.x), k: found.k, word: found.word } : null };
});
if (job1.some((r) => r.witness_t_le_16 !== null)) throw new Error('job1 expected no witness');

// Job 16: exclude every t in E^j O^t on n=7, q_1=53.
const n = 7n, v = read(n), p = v.p;
const q1 = (2n * 4n * p - 1n) / 3n; // k=1
if (q1 !== 53n) throw new Error('q1');
function v3(x) { let e = 0n; while (x % 3n === 0n) { e++; x /= 3n; } return e; }
if (v3(q1 + 1n) !== 3n) throw new Error('v3');
const rows = [];
for (let t = 1; t <= 10; t++) {
  const mod = 3n ** BigInt(t);
  const order = 2n * 3n ** BigInt(t - 1);
  const need = ((-1n % mod + mod) % mod * inverse(q1 % mod, mod)) % mod;
  let val = 1n % mod, j = null;
  for (let jj = 0n; jj < order; jj++) { if (val === need) { j = jj; break; } val = (val * 2n) % mod; }
  if (j === null) throw new Error('no solution');
  const M = 2n ** BigInt(t) * (2n ** j * q1 + 1n);
  const denom = 3n ** BigInt(t);
  if (M % denom !== 0n) throw new Error('not integral');
  const m = M / denom - 1n;
  rows.push({ t, least_j: String(j), order: String(order), m: String(m), m_lt_n: m < n });
}
// size bound: j < t*log2(3/2) + log2((n+1)/q1)
const sizeBound = (t) => t * Math.log2(1.5) + Math.log2(Number(n + 1n) / Number(q1));
for (const row of rows) {
  if (row.m_lt_n) throw new Error('unexpected win');
  const t = row.t;
  if (t <= 3 && row.least_j !== '0') throw new Error('expected j=0');
  if (t >= 4 && row.least_j === '0') throw new Error('j=0 should be illegal');
  if (Number(row.least_j) <= sizeBound(t)) throw new Error('least j should exceed size bound');
}

// Job 81: residue-class intersection with pinned B-form (B ≡ 10 mod 144).
const witnesses = [239, 167, 911, 48614395, 42631167, 82036793, 7, 11, 27];
const job81 = witnesses.map((x) => ({ x, mod144: ((x % 144) + 144) % 144, B_form: ((x - 10) % 144 + 144) % 144 === 0 }));
if (job81.some((r) => r.B_form)) throw new Error('unexpected B-form');
const families = [
  { name: '239+46656*q', base: 239, stride: 46656 },
  { name: '48614395+76527504*q', base: 48614395, stride: 76527504 },
];
for (const f of families) {
  if (f.stride % 144 !== 0) throw new Error('stride not multiple of 144');
  if (((f.base - 10) % 144 + 144) % 144 === 0) throw new Error('base in B-form');
}

function inverse(a, mod) {
  // mod is power of 3, a coprime to 3
  let t = 0n, newt = 1n, r = mod, newr = ((a % mod) + mod) % mod;
  while (newr !== 0n) { const q = r / newr; [t, newt] = [newt, t - q * newt]; [r, newr] = [newr, r - q * newr]; }
  if (r !== 1n) throw new Error('not invertible');
  return ((t % mod) + mod) % mod;
}

console.log(JSON.stringify({
  job1,
  job16: { n: 7, seed_q1: 53, v3_q1_plus_1: 3, size_bound: rows.map(r => ({ t: r.t, bound: sizeBound(r.t) })), rows },
  job81: { pinned_B_form: 'B ≡ 10 (mod 144)', witnesses: job81, families: families.map(f => ({ ...f, base_mod144: ((f.base % 144) + 144) % 144, stride_mod144: f.stride % 144 })) },
}, null, 2));
