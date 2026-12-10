#!/usr/bin/env node
/*
 * Independent BigInt replay for kill-ledger batch 1 (items 1, 16, 81).
 * Deliberately separate from replay.py: different language, different
 * arithmetic object (BigInt instead of Python int), independent forward
 * orbit walk for item 1, and independent modular search for least j.
 * No census; only the pinned instances named in KILL-LEDGER.md.
 */
import assert from 'node:assert/strict';

const B = (x) => BigInt(x);

function T(x) {
  return x % 2n === 0n ? x / 2n : (3n * x + 1n) / 2n;
}

function it(x, k) {
  for (let i = 0; i < k; i++) x = T(x);
  return x;
}

function E(x) { return 2n * x; }

function O(x) {
  assert.equal(x % 3n, 2n, `O illegal at ${x}`);
  return (2n * x - 1n) / 3n;
}

// Apply E^j then O^s sequentially; every O legality is checked in place.
function seq_EjOs(q, j, s) {
  let x = q * (2n ** B(j));
  for (let t = 0; t < s; t++) {
    if (x % 3n !== 2n) return null;
    x = (2n * x - 1n) / 3n;
  }
  return x;
}

// Closed form m+1 = 2^s (2^j q + 1) / 3^s, only when divisible.
function closed_EjOs(q, j, s) {
  const num = (2n ** B(j) * q + 1n) * (2n ** B(s));
  const den = 3n ** B(s);
  return num % den === 0n ? num / den - 1n : null;
}

function live(r, u) {
  return r >= 2n && u % 2n === 1n && (3n ** r * u) % 4n === 3n;
}

function p_of(r, u) {
  return T((3n ** r * u - 1n) / 2n);
}

function live_params(n) {
  let v = n + 1n, r = 0n;
  while (v % 2n === 0n) { v /= 2n; r += 1n; }
  return live(r, v) ? [r, v] : null;
}

// ---------------------------------------------------------------- job 1
// n=7, r=3, u=1, p=20. No m<7 reaches p under T.
assert.equal(live_params(1n), null);
assert.equal(live_params(3n), null);
assert.equal(live_params(5n), null);
assert.deepEqual(live_params(7n), [3n, 1n]);
assert.equal(it(7n, 5), 20n);
assert.equal(p_of(3n, 1n), 20n);
for (let m = 1n; m < 7n; m++) {
  let x = m, seen = new Set();
  let reached = false;
  while (!seen.has(x)) {
    if (x === 20n) { reached = true; break; }
    seen.add(x);
    x = T(x);
  }
  assert.equal(reached, false, `m=${m} unexpectedly reaches 20`);
}
console.log('job1 (node): n=7 least live; no m<7 reaches p=20');

// ---------------------------------------------------------------- job 16
// Two-run family E^j O^s from q_1=2429 on branch n=239.
const n = 239n, q = 2429n;
assert.deepEqual(live_params(n), [4n, 15n]);
assert.equal(p_of(4n, 15n), 911n);
assert.equal(O(E(E(911n))), q); // E^2 then O, matching q_k = E^{2k}O(p)
assert.equal(it(n, 6), 911n);
assert.equal(it(167n, 15), 911n);
assert.equal(q + 1n, 2n * (3n ** 5n) * 5n);

const least_j = (qq, s) => {
  const mod = 3n ** B(s);
  const period = 2n * (3n ** B(s - 1));
  for (let j = 0n; j < period; j++) {
    if ((2n ** j * qq) % mod === mod - 1n) return j;
  }
  return null;
};

const expected_j = [null, 0n, 0n, 0n, 0n, 0n, 162n, 648n];
const expected_m = [null, 1619n, 1079n, 719n, 479n, 319n];
for (let s = 1; s <= 7; s++) {
  const j = least_j(q, s);
  assert.equal(j, expected_j[s], `s=${s}: least j ${j}`);
  const lhs = (2n ** j * q + 1n) * (2n ** B(s));
  const rhs = n * (3n ** B(s));
  assert.ok(lhs > rhs, `s=${s} unexpectedly wins`);
  assert.equal(seq_EjOs(q, j, s), closed_EjOs(q, j, s));
  assert.ok(closed_EjOs(q, j, s) > n);
  if (s <= 5) assert.equal(closed_EjOs(q, j, s), expected_m[s]);
}
// s>=8: m+1 = 2^s * ((2^j q+1)/3^s) >= 2^s > n.
assert.ok(2n ** 8n > n);
console.log('job16 (node): least-j table and 2^s bound replay; multi-alternation 167 replays');

// ---------------------------------------------------------------- job 81
// Two named PR #41 chart families: base and stride mod 144, always != 10.
const charts = {
  route3: [48614395n, 76527504n],
  fixedInput: [239n, 46656n],
};
for (const [name, [a, step]] of Object.entries(charts)) {
  assert.equal(a % 144n, name === 'route3' ? 139n : 95n);
  assert.equal(step % 144n, 0n);
  assert.equal(a % 4n, 3n);
  assert.equal(step % 4n, 0n);
  assert.ok(live_params(a) !== null);
}
// S c => c % 144 = 10 (pinned upstream sparse_profile), hence c % 4 = 2.
// Live sources have n = 2^r u - 1 with r>=2, hence n % 4 = 3.
assert.equal(10n % 4n, 2n);
assert.notEqual(3n % 4n, 10n % 4n);
console.log('job81-residual (node): chart residues 139/95 mod 144; live 3 mod 4 vs sparse 2 mod 4');

// ---------------------------------------------------------------- job 81 enumerated
// (a) dropped 2^s factor: q=2,j=0,s=1 has true m=1, false m=0.
assert.equal(seq_EjOs(2n, 0n, 1n), 1n);
assert.equal(closed_EjOs(2n, 0n, 1n), 1n);
assert.equal((2n + 1n) / 3n - 1n, 0n); // phantom m=0 from the false formula
// (b) period 2*3^(s-1), not 3^s or 2*3^s: q=2,s=1 legal exactly at even j.
const legalJ = [];
for (let j = 0n; j < 6n; j++) if (seq_EjOs(2n, j, 1n) !== null) legalJ.push(j);
assert.deepEqual(legalJ, [0n, 2n, 4n]);
assert.deepEqual([0n, 2n, 4n].map((j) => seq_EjOs(2n, j, 1n)), [1n, 5n, 21n]);
// (c) s=0: every j legal, endpoint 2^j q; identity at j=0.
assert.deepEqual([0n, 1n, 2n].map((j) => seq_EjOs(2n, j, 0n)), [2n, 4n, 8n]);
assert.equal(seq_EjOs(7n, 0n, 0n), 7n);
// j=0, s>=1 boundary: q=2,s=2 fails at the second O.
assert.equal(seq_EjOs(2n, 0n, 2n), null);
assert.equal(closed_EjOs(2n, 0n, 2n), null);
// 3 | q: no legal j for s>=1 (first period checked).
for (const qq of [3n, 6n]) {
  for (const s of [1, 2, 3]) {
    const period = 2n * (3n ** B(s - 1));
    for (let j = 0n; j < period; j++) {
      assert.equal(seq_EjOs(qq, j, s), null);
    }
  }
}
console.log('job81-arithmetic (node): 2^s factor, period 2*3^(s-1), s=0 pinned by q=2');

console.log('kill-ledger node replay OK');
