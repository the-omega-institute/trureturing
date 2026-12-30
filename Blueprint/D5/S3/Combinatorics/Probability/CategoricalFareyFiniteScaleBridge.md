# Finite determinant bridge by exact consecutive Farey coin gaps

## Abstract

CategoricalFareyFiniteScaleBridge

For determinant caps 36 through 200, twelve forbidden-interval covers with 1606 blocks certify the lower scale thresholds needed by the terminal simplex conductor. Each block names an actual consecutive denomination pair; ordinary Lean reduction checks all inequalities and coverage. No native decision oracle, floating point or numerical approximation is used. The separate terminal simplex and actual positive-box attachment are not asserted in this producer.

**Theorem 1.1 (Consecutive coin obstruction).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.consecutive_coin_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.consecutive_coin_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative combination of q and q−1 with at most k total coins is at most kq; with at least k+1 coins it is at least (k+1)(q−1). Every integer strictly between these bounds is forbidden.

**Theorem 1.2 (Soundness of checked interval covers).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.gapCover_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.gapCover_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting at the left endpoint, each checked block excludes every scale through its inclusive right endpoint using one actual bounded consecutive coin test. Induction over the checked list excludes every scale below the terminal threshold.

**Theorem 1.3 (Exact finite bridge lower threshold).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.finite_bridge_scale_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.finite_bridge_scale_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every determinant cap from 36 through 200 belongs to one of twelve ranges. Use the smaller cap's checked consecutive-coin obstruction list to certify the range threshold. Every positive scale passing all its bounded consecutive coin tests must be at least that threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.consecutive_coin_gap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.finite_bridge_scale_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.gapCover_sound`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound](CategoricalFareyScaleLowerBound.md)
