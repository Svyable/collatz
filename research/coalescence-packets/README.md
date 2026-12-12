# Collatz coalescence research packets

These standalone exhibits do not change the production engine or the published PP-0008 release. No unrestricted proof, historical novelty, or filtered Residual11 coverage is claimed.

| Packet | Checked in Lean | Written argument, not yet fully ported |
| --- | --- | --- |
| [Profile214 census](profile214/Collatz-Bridge-Census.md) | All 123 depth-16 direct meetings from the known census and the smaller-orbit induction theorem | Equal-clock slope obstruction |
| [Cross-length envelope](cross-length/CROSS-LENGTH-ENVELOPE.md) | Unequal-clock progression and supporting odd-budget inequalities | Exact finite inverse padding cutoff at fixed odd budget |
| [Pure-climb barrier](pure-climb/PURE-CLIMB-BARRIER.md) | Integer shadow bounds, slope payment, and a two-halving family | Orbit-to-shadow reduction and pure-climb odd-surplus inequality |
| [Atlas depth](atlas-depth/ATLAS-DEPTH.md) | A whole progression with minimum meeting depth exactly six | Exact-depth CRT progressions for all climb lengths; explicit point outside every bounded atlas |

Run `bash research/coalescence-packets/verify.sh` from the repository with Lean 4.35.0-rc2, Node, and Python 3 available. The core-only proof files and numerical replay are checked separately; no Mathlib cache is needed.

## Next target

In the one-halving sector, the first new reverse branches start above the original input. Test whether their first return admits a *variable-depth* rank-decreasing transfer. Demonstrate a genuine reduction or a precise failing cylinder before expanding the atlas. The known two-halving route is a control, not a frontier. Do not report filtered coverage until the exact live residual is pinned and checked.
