# Global Grouped Scores from Interval Linear Programs

## Abstract

Two interval linear programs recover the grouped integer score on a two-change row path.

**Theorem 1.1 (Binary interval columns imply total unimodularity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.all_interval_cols_tu`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.all_interval_cols_tu` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Schrijver (2017). *A Course in Combinatorial Optimization*. URL: <https://homepages.cwi.nl/~lex/files/dict.pdf>.

*Commentary.*

In each column the entries are zero or one and the ones are consecutive in the finite row order. Every square minor then has determinant zero, one or minus one. This is the interval-matrix argument of Corollary 8.4c with the interval convention transposed.

**Theorem 1.2 (Two height residues recover the exact grouped maximin score).**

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
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalGroupedScore.grouped_best_eq_residue_max`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity](../../Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity.md)
