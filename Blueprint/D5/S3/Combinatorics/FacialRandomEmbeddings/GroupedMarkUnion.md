# Actual fixed-excess groups with a shared physical mask

## Abstract

Actual fixed-excess groups with a shared physical mask

**Theorem 1.1 (Positive physical true-mask coefficient weight).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.trueWeight_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.trueWeight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing positive true-mask normalizer is exposed without changing its statement or proof, enabling exact decision-theory prior normalization.

**Theorem 1.2 (Positive physical support-history coefficient weight).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.historyWeight_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.historyWeight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing proof is unchanged. Summing these positive history weights supplies nonnegative physical union weights for the exact guessing decoder.

**Theorem 1.3 (Exactly factored grouped support history).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_history_likelihood`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_history_likelihood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying actual frozen fixed-excess conditional support likelihoods with one shared through mask gives a single union containment condition, times a product of source support coefficients divided by the true mask normalizer to the group size. Resampling the mask per observation is a different experiment.

**Theorem 1.4 (Exact union probability).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_likelihood`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_likelihood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the literal support-history likelihood over its exact union fibre yields a diagonally weighted subset-incidence operator.

**Theorem 1.5 (Exact common union-to-history lift).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_common_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_common_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalizing the positive source support weights within the observed union fibre reconstructs each full support-history likelihood, with a kernel independent of the shared latent through mask.

**Theorem 1.6 (Exact grouped union normalization).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_column_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_column_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The grouped union law is normalized by partitioning the support histories and consuming the actual previous one-draw column normalization.

**Theorem 1.7 (Exact rank and nullity on feasible observable unions).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_rank_nullity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_rank_nullity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual matrix restricted to positive union coefficients on feasible through sets has independent rows by its positive diagonal subset-incidence minor. Kernel dimension is the difference between the feasible through and observed union cardinalities. The full support-size classification, minimum identifying group size and missing-union explicit inverse columns remain separate independently reviewed mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_history_likelihood`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_column_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_common_lift`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_likelihood`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.actual_grouped_union_rank_nullity`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.historyWeight_pos`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion.trueWeight_pos`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationRank](MarkObservationRank.md)
