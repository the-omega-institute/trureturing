# A divisor-ratio mean bound in a reduced progression

## Abstract

An upper bound on mean abundancy in a finite reduced arithmetic progression.

**Theorem 1.1 (Count each divisor in its residue class).**

Lean statement: `D5/S3/Arith/Abundancy/ReducedProgressionMean.divisor_ratio_sum_le`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Abundancy/ReducedProgressionMean.divisor_ratio_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a be positive and coprime to b. Suppose a+bi is at most Y for every integer i from 0 through N-1. The sum of the divisor ratios σ(a+bi)/(a+bi) is at most N times the sum of 1/d² over 1≤d≤Y, plus the sum of 1/d over the same interval. If d divides one term, d is coprime to b and every other hit lies in the same index class modulo d. Counting at most N/d+1 hits and summing with weight 1/d yields the estimate.

**Theorem 1.2 (A term with divisor ratio below two).**

Lean statement: `D5/S3/Arith/Abundancy/ReducedProgressionMean.exists_divisor_ratio_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Abundancy/ReducedProgressionMean.exists_divisor_ratio_lt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the upper bound on the sum is strictly below 2N, at least one index i<N gives σ(a+bi)/(a+bi)<2. This supplies the small-divisor-ratio half of the arithmetic construction comparing two base-64 children of a common Robin address.

## References

- Truth anchor: `D5/S3/Arith/Abundancy/ReducedProgressionMean.divisor_ratio_sum_le`
- Truth anchor: `D5/S3/Arith/Abundancy/ReducedProgressionMean.exists_divisor_ratio_lt_two`
- Dependency: [D5/S3/Arith/GoldenResource/ObjectiveCore](../GoldenResource/ObjectiveCore.md)
- Dependency: [D5/S3/Arith/Robin/PrimeFiberPropagation](../Robin/PrimeFiberPropagation.md)
