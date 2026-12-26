# Row-multiset certificates for interval height programs

## Abstract

A real height program with interval columns has an integral dual certificate.

**Definition 1.1 (Feasible height-program scores).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On finite row and column types, each real coordinate ranges from zero to its real capacity. An integer matrix weights the coordinates in each row. The height plus the weighted sum must be at most the row's real offset. The score is the height times a natural coefficient plus an integer linear form in the coordinates.

**Definition 1.2 (Costs of row multisets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the same finite row and column types, choose as many rows, counting repetitions, as the height coefficient. Add their real offsets and pay each real capacity times the positive part of its integer objective coefficient minus the sum of the selected rows' integer entries in that column.

**Theorem 1.3 (The real optimum equals the cost of a cheapest row multiset).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Schrijver (2017). *A Course in Combinatorial Optimization*. URL: <https://homepages.cwi.nl/~lex/files/dict.pdf>.

*Commentary.*

Take a nonempty finite linearly ordered row set and a finite column type. Assume binary matrix entries, with the ones of each column forming an interval in that order, and nonnegative real capacities. Row offsets are real, the height coefficient is natural, and box objective coefficients are integers. Both the real maximum and the integral row-multiset minimum are attained and their values agree.

Finite strong duality supplies real multipliers. Split the unrestricted height into two nonnegative variables to obtain the exact mass equation. The multiplier matrix is the transpose of the interval matrix with an all-ones column, augmented by signed unit slacks. Multipliers have an upper bound from their total mass and the slacks can be bounded using the integer objective coefficients. The integral box-fiber maximizer then supplies integral multipliers without increasing cost. The real capacities and offsets appear only in the dual objective.

**Theorem 1.4 (With height coefficient two, only two rows are needed).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the same nonempty finite row order, finite column type, binary interval matrix, real offsets and nonnegative real capacities. With height coefficient two and all coordinate coefficients one, some feasible height and counts attain the sum of two row offsets and the capacities of columns that neither row contains. This attained score is at most the cost for every pair. A row may be chosen twice. This evaluates each supplied interval LP in the grouped score formula. It leaves the existence of a two-change order and the equality of real and grid ticks for mixed offset parity as separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts`
- Dependency: [D5/S3/Analytic/Convexity/FiniteStrongDuality](../../Analytic/Convexity/FiniteStrongDuality.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CostCoupling](../../Geometry/ProbabilityTransport/CostCoupling.md)
