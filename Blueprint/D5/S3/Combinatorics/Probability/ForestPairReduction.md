# Forest pair mass identifies categorical three-channel fibres

## Abstract

ForestPairReduction

**Theorem 1.1 (Forest endpoint incidence has zero integer kernel).**

Lean statement: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_endpoint_kernel_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_endpoint_kernel_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty support of nonzero pair weights must have an endpoint leaf, contradicting a zero marginal there.

**Theorem 1.2 (Exact three-to-two categorical marginal equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_three_marginal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_three_marginal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two marginals determine distinct-pair totals; the third is unchanged under grouping cells by edge pair.

**Theorem 1.3 (Actual reduced controlled-meet observations).**

Lean statement: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_actual_two_channel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_actual_two_channel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reuses the actual protected positive-horizon row and column observation equivalences for zero-extended tables. The original three-channel completion, induced-cycle Markov degree, Hall and dimension results are proved in the companion theory, not asserted here as native.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_actual_two_channel_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_endpoint_kernel_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/ForestPairReduction.forest_three_marginal_iff`
- Dependency: [D5/S3/Combinatorics/Probability/MeetCompletionMarkov](MeetCompletionMarkov.md)
