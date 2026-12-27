# Zero- and One-Error Reports for Grid Matchings

## Abstract

For a finite set of selected cells and a finite indexed family of matchings that cover the selected pairs on distinct rows and columns, zero total report errors are possible exactly when the selected cells lie in one row or column. A second case becomes possible with one error.

**Definition 1.1 (Different rows and columns).**

Lean statement: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Apart`

*Formalization.* `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Apart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two cells are apart if their first coordinates differ and their second coordinates differ.

**Definition 1.2 (Single line).**

Lean statement: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.OneLine`

*Formalization.* `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.OneLine` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Either every selected pair shares its row or every selected pair shares its column. This includes the empty selection.

**Definition 1.3 (Reports and total errors).**

Lean statement: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.HasReport`

*Formalization.* `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.HasReport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each index the report marks at most one cell of the matching. The error is the sum of the sizes of the symmetric differences between these marks and the selected cells in each matching.

**Definition 1.4 (One pair at one index).**

Lean statement: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Exceptional`

*Formalization.* `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Exceptional` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There is a unique unordered selected pair on distinct rows and columns, and exactly one index contains both cells. Repeated matchings count at each of their indices.

**Theorem 1.5 (Exact classification).**

Lean statement: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.low_error_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.low_error_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each matching restricted to the selection has no two cells in the same row or column, and every selected pair on distinct rows and columns appears together at some index. For a budget of zero or one, a report is possible exactly for a single line or, at budget one, the exceptional pair case with at most three selected cells.

A matching containing k selected cells costs at least k−1 errors when k is positive. This cost is attained by marking one of those cells, with an empty report when k is zero. With a feasible budget of at most one, a pair on distinct rows and columns consumes the budget at its containing index. That matching contains exactly those two selected cells, and all other indices contain at most one.

If every pair shares a coordinate, all selected cells lie on one line. If there is a unique pair on distinct rows and columns, every further selected cell shares a row or column with each endpoint and must be one of the other two corners of their rectangle. Those two corners are also on distinct rows and columns, so at most one can be selected.

## References

- Truth anchor: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Apart`
- Truth anchor: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.Exceptional`
- Truth anchor: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.HasReport`
- Truth anchor: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.OneLine`
- Truth anchor: `D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors.low_error_iff`
