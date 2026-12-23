# Cesaro orthogonality of finite exponential packets

## Abstract

Distinct unit complex frequencies have diagonal finite-packet square energy.

**Definition 1.1 (CharacterAverage).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex number z and natural N, the character average is (sum_(n<N) z to the nth power)/N. Its value at N=0 is zero.

**Theorem 1.2 (CharacterAverage tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every unit complex z, the character average tends to one when z=1, and to zero when z differs from one.

**Theorem 1.3 (Finite packet energy tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.finite_packet_energy_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.finite_packet_energy_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be a finite set in any index type, and let r and c be complex functions on that type. Assume that r has unit norm at each point of s and is injective on s. Then the average of the squared norm of sum_(j in s)c(j) times r(j)^n, over n<N, tends to the sum over s of the squared norms of c(j). Empty s is included.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.characterAverage_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Orthogonality.finite_packet_energy_tendsto`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Angle](Angle.md)
