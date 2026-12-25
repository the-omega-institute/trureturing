# Exact grouped physical mark inverse

## Abstract

Exact grouped physical mark inverse

**Theorem 1.1 (Exact physical grouped Möbius inverse).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_left_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_left_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive grouped union weights on every feasible mask give the actual square conditional group channel a signed subset inverse. Intervals consist of all feasible through masks, not only one-draw observed supports.

**Theorem 1.2 (Normalization on feasible grouped unions).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_square_column_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_square_column_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive-length group, every incompatible or infeasible union has zero mass. Restricting the actual union law to feasible masks preserves the column normalization.

**Theorem 1.3 (Signed inverse preserves total probability mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact inverse of the actual square stochastic group law has unit column sums; the difference of any two inverse columns therefore has zero total mass.

**Theorem 1.4 (Exact grouped inverse absolute column norm).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse column absolute sum is the sum of the powered conditional true weights over feasible subsets, divided by the actual positive union-history weight.

**Theorem 1.5 (Exact adjacent-size inverse separation).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_adjacent_column_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_adjacent_column_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Inverse columns of adjacent cardinalities have opposite signs on their common nonzero support. Their exact absolute separation equals the sum of their absolute column norms; asymptotic conditioning and normalized Jordan extremizers remain separate written results.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_adjacent_column_distance`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_norm`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_inverse_column_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_left_inverse`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse.actual_grouped_square_column_sum`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion](GroupedMarkUnion.md)
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse](MarkObservationInverse.md)
