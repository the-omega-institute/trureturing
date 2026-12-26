# Global Grouped Scores from Interval Linear Programs

## Abstract

Two interval linear programs recover the grouped integer score on a two-change row path.

**Definition 1.1 (Disagreement with the first row).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite row order and arbitrary column type with Boolean membership, the matrix entry is one where the row disagrees with the first row and zero otherwise.

**Theorem 1.2 (The ones form one interval of rows).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under at most two adjacent changes in each Boolean membership column, the disagreement column is one at every row lying between any two of its one entries.

**Definition 1.3 (Root-dependent coordinate reflection).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With subtraction available, keep a coordinate when the root row contains its column. Otherwise subtract the coordinate from its capacity.

**Theorem 1.4 (Reflection applied twice).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For coordinates in an additive commutative group, reflecting twice using the same membership and capacities gives the original function.

**Theorem 1.5 (Coordinate reflection preserves the box).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a linearly ordered additive commutative group with order-compatible addition, if every coordinate is between zero and its capacity, every reflected coordinate is in the same interval.

**Definition 1.6 (Coefficient of a Boolean membership bit).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.coeff`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.coeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A true membership bit has integer coefficient one. A false bit has coefficient negative one.

**Definition 1.7 (The original score at a listed row).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.originalRows`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.originalRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finitely many columns and coordinates in a commutative ring, add the cast integer offset to twice the sum of the signed coordinates in a row of a nonempty finite order.

**Definition 1.8 (Offset after reflection).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedOffset`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finitely many columns with integer capacities, add twice the sum of the signed capacities of the columns absent from the first row to the original row's integer offset.

**Definition 1.9 (The score in oriented coordinates).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedRow`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finitely many columns and coordinates in a commutative ring, take the cast oriented offset plus twice the sum of all coordinates, then subtract four times the sum of the coordinates where the row disagrees with the root.

**Theorem 1.10 (The same score in both orientations).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orient_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orient_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finitely many columns and coordinates in a commutative ring, the original score of the reflected coordinates equals the oriented score of the unreflected coordinates at each listed row.

**Theorem 1.11 (Offsets share the first row's parity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.offsets_same_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.offsets_same_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonempty finite listing of rows in a finite direction cover and any natural radius, the integer offsets at every listed row and the root agree modulo two.

**Theorem 1.12 (Binary interval columns imply total unimodularity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.all_interval_cols_tu`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.all_interval_cols_tu` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Schrijver (2017). *A Course in Combinatorial Optimization*. URL: <https://homepages.cwi.nl/~lex/files/dict.pdf>.

*Commentary.*

In each column the entries are zero or one and the ones are consecutive in the finite row order. Every square minor then has determinant zero, one or minus one. This is the interval-matrix argument of Corollary 8.4c with the interval convention transposed.

**Theorem 1.13 (Two height residues recover the exact grouped maximin score).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.grouped_best_eq_residue_max`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.grouped_best_eq_residue_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Schrijver (2017). *A Course in Combinatorial Optimization*. URL: <https://homepages.cwi.nl/~lex/files/dict.pdf>.

*Commentary.*

List all rows of a nonempty cover in an order where each occupied membership pattern changes at most twice. Repeated rows are allowed. Reflect the count in its capacity when the pattern is absent from the root row, and absorb the translation into each row offset. Let B mark where membership differs from the root. Each column of B is an interval. With reflected counts y, the row score is its translated offset plus twice the sum of y minus four times its row of B applied to y.

Subtract the common offset parity p and divide each translated offset by two to obtain a_i. For e equal to zero or one, maximize four times the height t plus twice the sum of y plus 2e+p. Each group has capacity equal to its number of axes times the integer part of half the radius. The other constraints bound t+(By)_i by the integer floor of (a_i-e)/2. The larger of the two real program optima equals the original grouped integer score. Each program has integral maximizing coordinates.

For fixed integer counts, put q equal to the minimum of a_i minus 2(By)_i. The remainder of q on division by two selects the residue that recovers the score exactly. To pass from real program optima to integer coordinates, add the all-ones height column and identity slack columns. Sorting minor rows and taking first differences reduces interval columns to directed incidence, as in Schrijver's Corollary 8.4c with the interval convention transposed. The least rounded right-hand side minus the sum of capacities is feasible at any allowed counts. Raising a lower height to this bound improves the objective. Translate the bound to zero to bound the height and slacks above by the shifted right-hand sides. The resulting integer box fiber supplies an integral maximizer, using the same tight-constraint principle as Theorem 8.1.

When the original offsets agree modulo four, the translated offsets still agree modulo four. The parity of a at the root selects the winning residue. Its optimum exceeds the other by two and equals the maximum score on the original real count box. The proof assumes the supplied row order and makes no claim about an order search or solver running time.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.all_interval_cols_tu`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.coeff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.grouped_best_eq_residue_max`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.offsets_same_parity`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.opposedCol_interval`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orient_exact`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedOffset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.orientedRow`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.originalRows`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_bounds`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.reflect_involutive`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity](../../Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity.md)
