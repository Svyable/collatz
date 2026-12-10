# U1d — Unbounded first M2 meeting origins in the \`r=2, h=2\` even-exit family

**Status: exact written proof + finite integer replay; NOT yet Lean-certified as an
infinite-family theorem. The unrestricted Collatz conjecture remains open.**

This isolates a *uniformly valid obstruction* to any universal multiplicative
bound on the **first** second-meeting (M2) origin \(m'/n\), even when the
original input satisfies the hard initial \(r=2,h=2,g=1\) shape and its exit has
\(g'=1\). It does **not** refute a bound under additional least-counterexample
premises, nor imply that subsequent meetings never descend.

## Exact theorem (written)

Let \(T(x)=x/2\) when \(x\) is even, and \(T(x)=(3x+1)/2\) when odd.
For each integer \(k\ge0\), set

\[
s=12k+11,\quad
u=\frac{2^{s+1}-1}{9},\quad
n=4u-1=\frac{8\cdot 2^s-13}{9},\quad
y=2^s-1,\quad
m'=\frac{3^s-3}{8}.
\]

All these numbers are positive integers. The following hold:

1. \(n\equiv27\pmod{32}\), \(v_2(n+1)=2\), and the first climb has
   \(g=v_2(9u-1)=1\), \(h=v_2(3u-1)=2\).
2. \(T^3(n)=y\). The exit \(y\) has climb length \(s\), \(g'(y)=v_2(3^s-1)=1\),
   twin valuation \(g_m=v_2(3^{s-1}-1)=3\), and an odd witness
   \(B=(3^{s-1}-1)/8\).
3. The second meeting fires without an intervening descent:
   \[
   T^{s+7}(n)=T^{s+4}(y)=T(m'),\quad m'=3B.
   \]
4. The ratio of this **first M2 meeting origin** to the original \(n\) is
   unbounded over \(k\). Explicitly
   \[
      \frac{m'}{n}
      =\frac{9(3^s-3)}{8(8\cdot2^s-13)}
      >\frac9{128}\left(\frac32\right)^s
      \longrightarrow+\infty.
   \]

## Proof (exact, no statistical assumptions)

**Integrality and initial class.** Because \(2^6\equiv1\pmod9\) and
\(s+1=12(k+1)\), the integer \(2^{s+1}-1\) is divisible by 9. Its
quotient \(u\) is odd. Thus \(n=4u-1\) has \(v_2(n+1)=2\).
From \(9u=2^{s+1}-1\) obtain
\(9u-1=2(2^s-1)\); hence \(g=1\). Moreover
\[
3u-1=\frac{2^{s+1}-4}{3}
=4\,\frac{2^{s-1}-1}{3}.
\]
As \(s-1\) is even, \(2^{s-1}-1\) is divisible by 3; it is odd, so
\((2^{s-1}-1)/3\) is odd and \(h=2\).
The identity \(9n=8\cdot2^s-13\) gives
\(9n\equiv-13\pmod{32}\). Since \(9\cdot27\equiv-13\pmod{32}\),
\(n\equiv27\pmod{32}\).

**Exit and valuations.** Directly,
\[
4u-1\xrightarrow{T}6u-1\xrightarrow{T}9u-1
\xrightarrow{T}(9u-1)/2=2^s-1=y.
\]
Since \(s\) is odd, \(3^s-1\equiv2\pmod4\), giving \(g'(y)=1\).
Also \(s-1\equiv2\pmod4\), while \(3^4\equiv1\pmod{16}\).
Consequently \(3^{s-1}\equiv9\pmod{16}\);
\(g_m=3\) and \(B=(3^{s-1}-1)/8\) is odd.

**Meeting.** All \(s\) steps of the climb of \(y=2^s-1\) are odd,
so \(T^s(y)=3^s-1\), followed by
\[
T^{s+1}(y)=\frac{3^s-1}{2}=12B+1=4(3B)+1=4m'+1.
\]
For every odd \(m\), the independently Lean-certified identity
\(T^3(4m+1)=T(m)\) applies. Here \(m'=3B\) is odd. Composing
\(T^3(n)=y\) and this identity proves the meeting at \(s+7\) steps.
The first exit \(y\) exceeds \(n\), and all subsequent odd-climb
points grow before \(4m'+1\), so the usual immediate-descent check
does not preempt this M2 witness.

**Unbounded growth.** Since \(s\ge11\), \(3^s-3\ge3^s/2\), and
\(8(8\cdot2^s-13)<64\cdot2^s\).
The displayed lower bound follows. As \(s=12k+11\to\infty\),
the geometric factor \((3/2)^s\) diverges, so no single constant
\(C\) can bound \(m'/n\) for all \(k\).

## Exact sample witnesses (not the proof)

| \(k\) | \(s\) | original \(n\) | first M2 \(m'\) | ratio (approx.) |
|--:|--:|--:|--:|--:|
| 0 | 11 | 1,819 | 22,143 | 12.17 |
| 1 | 23 | 7,456,539 | 11,767,897,353 | 1,578.20 |
| 2 | 35 | 30,541,989,659 | 6,253,943,137,374,963 | 204,765.41 |

Run:

\`\`\`sh
python3 scripts/u1d_unbounded_first_meeting.py --self-test
python3 scripts/u1d_unbounded_first_meeting.py --k-max 20
\`\`\`

The replay asserts initial valuations, exact iterates, parity, residue class,
the first meeting and monotone growth in these **finite** cases, using
arbitrary-precision integers. It is a regression, not a proof of the infinite theorem.

## Exact scope of the negative result

A **universal constant-size bound on the first M2 witness** is impossible for
the full structural \(r=2,h=2,g=1,g'=1\) family. This includes instances of the
sharp \(n\equiv27\pmod{32}\) class identified by the separate residue analysis.
It does *not* establish that every such \(n\) is a possible least nonterminating
origin after every other certificate. Thus it does *not* disprove a bound for a
narrower admissible subset with additional minimality or cycle premises.

Even though the first meeting origin can become arbitrarily large, the
**iterated** meeting procedure might still eventually reach a smaller
origin. That uniform termination theorem is precisely the remaining open
high-leverage problem (U1a/U1c/U1e). Neither M2/R2 nor any finite sweep
establishes that Collatz is true.

## Source boundaries

- Original M2/R2 algebra and finite F replay:
  [Svyable/unsolved-math-lab PR #39](https://github.com/Svyable/unsolved-math-lab/pull/39),
  source commit \`7ed84a48d790e4f97cab3be4d9b4e64513090cd0\`.
- Local canonical Lean port: [Svyable/collatz PR #3](https://github.com/Svyable/collatz/pull/3),
  whose certification and merge status must be checked independently.
- The initial odd shortcut meeting \(T^3(4m+1)=T(m)\) is already
  Lean-certified in \`Collatz/Certified.lean\` at \`e16777c\`.
- No connection to the undefined Principia \`(2;1,4)\` profile is assumed.
- No novelty, priority, full Collatz proof, or Lean certification of the
  *infinite-growth* part is claimed here.
