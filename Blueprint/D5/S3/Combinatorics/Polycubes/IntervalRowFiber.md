# Integer Root Heights on Two-Change Row Paths

## Abstract

A row path with at most two membership changes per group admits integer root-height maximizers.

**Theorem 1.1 (An integer edge vector with a nonempty real fiber admits an integer root-height maximizer).**

Lean statement: `D5/S3/Combinatorics/Polycubes/IntervalRowFiber.grouped_root_height_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/IntervalRowFiber.grouped_root_height_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Order the covering rows along a path. For each occupied membership pattern, use the capacity equal to its number of axes times the integer part of half the radius. Complement the membership bit when the root bit is zero. The edge column records half the parent-minus-child difference of the root-oriented signed column.

Suppose each pattern changes membership at most twice along the path. A column then has at most one positive unit entry and at most one negative unit entry. Fill any absent endpoint with a dummy vertex to represent it as a signed incidence column with the dummy row deleted. The resulting edge matrix is totally unimodular.

Fix an integer edge vector with a nonempty real fiber in the capacity box. The optimizing face for the sum of the oriented counts has an extreme point of the same fiber. The edge equalities and tight coordinate bounds determine that point uniquely, since a nonzero direction preserving them would allow a move in both directions. Their matrix is a row submatrix of the edge matrix stacked with the identity. It remains totally unimodular, so the integral solution theorem supplies integer counts in the tight system. Uniqueness identifies them with the original maximizing point.

Zero capacities and constant membership columns are allowed. These conclusions apply within each integer edge fiber of the supplied path. An optimization that allows noninteger edge vectors requires a separate justification.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/IntervalRowFiber.grouped_root_height_attained`
- Dependency: [D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick](CompactGroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick](TreeGroupedFillTick.md)
- Dependency: [D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity](../../Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity.md)
- Dependency: [D5/S3/HomologicalAlgebra/TotalUnimodularL1Repair](../../HomologicalAlgebra/TotalUnimodularL1Repair.md)
