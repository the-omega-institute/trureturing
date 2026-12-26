# Row-multiset certificates for interval height programs

## Abstract

A real height program with interval columns has an integral dual certificate.

**Definition 1.1 (Feasible height-program scores).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each row bounds the height plus its selected box coordinates. The score is the height times a natural coefficient plus an integer linear form in the box coordinates.

**Definition 1.2 (Costs of row multisets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts`

*Formalization.* `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose as many rows, counting repetitions, as the height coefficient. Add their offsets and pay each capacity times the positive part of its objective coefficient minus the selected rows' coverage count.

**Theorem 1.3 (The real optimum equals the cost of a cheapest row multiset).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Schrijver (2017). *A Course in Combinatorial Optimization*. URL: <https://homepages.cwi.nl/~lex/files/dict.pdf>.

*Commentary.*

Assume at least one row, a common linear row order in which the ones of each column form an interval, and nonnegative real capacities. Row offsets are real and box objective coefficients are integers. Both the real maximum and the integral row-multiset minimum are attained and their values agree.

Finite strong duality supplies real multipliers. Split the unrestricted height into two nonnegative variables to obtain the exact mass equation. The multiplier matrix is the transpose of the interval matrix with an all-ones column, augmented by signed unit slacks. Multipliers have an upper bound from their total mass and the slacks can be bounded using the integer objective coefficients. The integral box-fiber maximizer then supplies integral multipliers without increasing cost. The real capacities and offsets appear only in the dual objective.

**Theorem 1.4 (With height coefficient two, only two rows are needed).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all box objective coefficients equal one, the cheapest certificate pays the two offsets and the capacities of columns that neither row contains. A row may be chosen twice. This evaluates each supplied interval LP in the grouped score formula. It leaves the existence of a two-change order and the equality of real and grid ticks for mixed offset parity as separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.heightValues`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.height_pair_of_intervals`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.interval_height_attained_duality`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalHeightDual.multisetCosts`
- Dependency: [D5/S3/Analytic/Convexity/FiniteStrongDuality](../../Analytic/Convexity/FiniteStrongDuality.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CostCoupling](../../Geometry/ProbabilityTransport/CostCoupling.md)
