# Adaptive parity-defect exclusion on the seam-49 subray

Use the shortcut Collatz map T. This note uses the clock-78 source and parent
progressions from #81–82, at Principia pin
`11eed2df36508618af4ec2a3df933af752e8d6d2`. Write
`s = Y + C j`, `B = B0 + D j` for the constants in the replay, with j a
nonnegative integer. The source s is at clock 78, not the initial parent B.

**Claim (written proof with finite BigInt certificate, not Lean).** If
`B ≥ 2^438` and at most three of the first 370 steps from s are even,
each of B and `9B−1` reaches an integer x with `196609 x < B` by
clock 438. These are both forward wallets inside the parent bit-length horizon
of #82, so the parent is outside the pinned Residual11. The three even
positions are unrestricted within the window. Nothing is assumed about the
source parities after that window. The result does not prove all seam-49
parents pay and does not assert Collatz.

## Exact bridge

1. For any finite prefix w of k source parities, write its affine map
   `(g*s+a)/2^k`. Its unique odd-denominator rational preimage of −1 is
   `s* = (−2^k−a)/g`. This anchor follows w then stays at −1;
   the verifier independently checks the prefix parities and endpoint.
2. Feed the same anchor to the parent relation:
   `B* = B0 + (D/C)(s*−Y)`. If s agrees with s* in h shortcut
   parities, then s and s* are congruent modulo `2^h`: their common
   affine word map has odd numerator slope and both output values are
   2-adic integers. Since v₂(D/C)=68, B and B* agree modulo `2^(68+h)`,
   and so do `9B−1` and `9B*−1`. An input congruence modulo `2^m`
   fixes its first m parities: every step loses at most one binary digit.
3. For a parent arm, let the checked prefix of length i have map
   `(g_i*x+a_i)/2^i`, K=1 or 9, and put
   `slack = 2^i − 196609 K g_i`. If slack is positive and
   `196609 a_i < slack · 2^438`, then every lift with
   `B ≥ 2^438` pays strictly, since its initial input is at most K B.
   Let h be the maximum of zero and the two wallet clocks minus 68.
   Matching the source anchor through h steps therefore pays both arms.
4. Start with empty w. At a node, either the actual source matches the
   anchor through h (paid), or it has a first additional even step after w
   and before h. The checker includes a child for every such position.
   After three extra evens there is no legal fourth before h≤370, by the
   hypothesis. This proves coverage by induction on the remaining even
   budget. It does not rely on sampling or on periodicity of positive orbits.

## Replay

Run `node research/profile-seam49-sparse-defects/verify.mjs`. The exact replay
checks 31,380 nodes (1, 40, 1,132 and 30,207). The largest searched prefix
length is 213; the left and right clocks are at most 414 and 438 respectively.
An independent direct replay on a 466-bit positive lift with even positions
10, 66 and 168 (zero-indexed) pays at clocks 80 and 438. The lift is generated
in the verifier by solving the anchor congruence and adding a positive
multiple of its modulus. No kernel certificate is included.
