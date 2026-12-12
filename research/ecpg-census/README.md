# EC-LCPG census: concrete loc/ent charge drop — falsified for 193/222

Stacked on PR #100 (entropy-coupled location-charged paid gate,
head `6abb349`), which pinned the certificate format
`Φ = rank + loc + ent`, strict payment, equality unpaid, and named
the next step: survivor census assigning concrete `loc`/`ent`,
testing uniform cap + strict charge drop, falsifier first.

**Labels exact: Lean core certified (below); census computational
(`check.py`, `python3 -O` safe); concrete instantiation
FALSIFIED as a non-ray license; uniform license OPEN; no
Collatz / Residual11 / StepOn / discharge claim; not
submission-ready.**

## Concrete charges

Profile pair `L = 10+144k`, `R = 89+1296k`, `k = 2+3j`, equal
clock `a`, values `x = T^a L`, `y = T^a R`, odd counts `oL, oR`:

- `ent = |oL − (oR+2)|` — entropy defect (`+2 = log₃(1296/144)`;
  affine coefficients match iff `oL = oR+2`);
- `loc = 0` if `x = y` else `1` — location mismatch, refined by
  the value gap `|x−y|`;
- `charge = ent + loc`. Drop-to-zero at equal rank is the
  charge-drop payment PR #100's gate would need against a
  ray-normalized parent (parent charge `0`).

## Census verdict (222 survivors, `check.py`)

- **29/222 attain charge 0** (clock `a ≤ 122`) — exactly the ray
  population of #97. This concrete `loc`/`ent` buys them and
  nobody else.
- **193/222 floored at charge ≥ 1 at every clock, forever**:
  every pre-entry clock and both cycle-entry parities checked
  (entry `a ≤ 275`); Lean `charge_floor_after_cycle` extends the
  floor to all later clocks. Min-charge distribution
  `{1: 93, 2: 25, 3: 75}`.
- Split of the 193: **93 attain `ent = 0`** (diff-2 clock) but are
  loc-floored; refined min gap `1..331` (31 gap-1 near-meets,
  57 ≤ 3, 82 ≤ 10). **100 never attain `ent = 0`** pre-entry
  (min ent defect `{1: 21, 2: 79}`), min charge 2–3.
- No equal-clock meet with diff ≠ 2 pre-entry in 222/222.
- Weighted charge `wE·ent + wL·loc` floored for all weights
  `1..4 × 1..4` (Lean: all positive weights).
- Affine gap at the min-charge clock, parity-uniform class
  `k = r + 2^a t`: coefficients equal for exactly 122 = 29+93
  (gap constant in `t`; zero iff ray, else floored nonzero);
  the other 100 have nonzero slope and gap exceeds cap 1000 at
  an explicit `t` — **no uniform cap** for refined location
  charge off the diff-2 classes.
- Controls: positive `j=18369, 421110` charge 0; falsifier
  `j=741` floor 1 with gap-1 near-meet; boundary
  `j=54006, 92224, 244470` charge 1 at diff-2 opposite cycle
  points. Independent from-scratch re-derivation agrees; floor
  spot-checked at entry+7/+12.

## Lean core (`ChargeFloor.lean`, core-only, no imports)

- `charge_eq_zero_iff` — charge 0 iff meet + diff 2: the concrete
  charges collapse to the ray condition. Drop-to-zero is ray
  payment, not a new edge class.
- `charge_pos_of_not_ray`, `weighted_charge_pos_of_not_ray` —
  floor 1 off-ray, any positive reweighting.
- `charge_periodic_after_entry`, `charge_floor_after_cycle` —
  2-periodicity after `{1,2}` entry; entry-parity floor ⟹
  forever floor.
- `affine_gap_unbounded`, `capped_affine_gap_slope_zero`,
  `capped_affine_gap_drop_iff_zero`, `const_gap_floor` — capped
  affine gap + drop-to-zero ⟹ identically zero (ray). Cap and
  drop cannot coexist off-ray; diff-2 non-meet gap is constant
  and floored.
- `ec_floor_unpaid` — PR #100 gate tie: equal rank, witness
  charge ≥ 1, parent charge ≤ 1 ⟹ unpaid; boundary `1 = 1` is
  Φ-equality, unpaid. Payment needs parent charge ≥ 2 from the
  same formula; ray-normalized parent supplies 0.

QA: `lean -DwarningAsError=true` (v4.35.0-rc2) exit 0;
`#print axioms` for all 10 theorems ⊆ {propext, Classical.choice,
Quot.sound}; zero sorry/admit/native_decide. Checker PASS under
`python3` and `python3 -O`.

## Wall / constraint left behind

The failed attempt leaves a constraint the next candidate cannot
ignore: a uniform non-ray license needs charges that do **not**
factor through the (meet, odd-diff) state, are **not** an affine
value gap at a parity-uniform clock, have a cap independent of
the progression parameter, drop strictly at equal rank against a
parent charge produced by the same formula (≥ 2, not tuned per
survivor), and carry label invariance under the resulting gate.
That uniform license is still the flip lemma; this packet kills
the concrete (ent-defect, loc-mismatch/gap) instantiation and
pins why: charge floor 1 for 193/222, forever.
