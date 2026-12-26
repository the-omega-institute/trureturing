# MarkObservationRank

## Abstract

MarkObservationRank

**Theorem 1.1 (Actual likelihood subset matrix).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual pinned physical mark-support likelihood is a positively row-and-column scaled inclusion matrix.

**Theorem 1.2 (Actual observation rows independent).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rows_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rows_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at the feasible true-through column equal to each observation support gives full row independence by finite subset induction.

**Theorem 1.3 (Actual rank and nullity).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rank_nullity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rank_nullity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact physical observation matrix has full row rank and nullity equal to the difference of feasible input and observation cardinalities.

**Theorem 1.4 (Missing support gives rank loss).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_missing_support_rank_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_missing_support_rank_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any feasible mask absent as an observation support forces a positive kernel dimension.

**Theorem 1.5 (Actual conditional probability normalization).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_column_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_column_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual fixed-excess through-mask column sums to one over the feasible physical observation supports.

**Theorem 1.6 (Actual invisible signed mask law).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_signed_law`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_signed_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A missing support produces a nonzero zero-total input law with vanishing real physical mark-support readout.

**Theorem 1.7 (Exact physical projection injectivity).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_injective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual fixed-excess mark-support probability map is injective exactly when every feasible through set itself occurs as an observation support.

**Theorem 1.8 (Actual disjoint indistinguishable probability laws).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_probabilities`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_probabilities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Noninjective actual mark observation admits two disjoint normalized mask laws at total variation one with identical observed support laws. The full-mark common lifting proof remains separate mathematical work.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_probabilities`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_indistinguishable_signed_law`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_coefficient`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_column_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_matrix_injective_iff`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_missing_support_rank_loss`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rank_nullity`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank.actual_rows_independent`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient](MarkObservationCoefficient.md)
