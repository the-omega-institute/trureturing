# Finite inequalities for the signed two-mode endpoint

## Abstract

One-bit moment comparisons and the two-mode projection weight bound.

The one-bit noise step under uniform measure has diagonal weight (1 + λ)/2 and off-diagonal weight (1 − λ)/2, where λ² = 2/3. In the two-bit comparison, the strict one-bit inequality detects a nonconstant fiber even when one coordinate is zero.

**Theorem 1.1 (Centered moment comparison).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real a and b with −a ≤ b ≤ a, the cube of a⁴ + 4a²b² + 4b⁴/9 is at most the fourth power of a³ + 3ab².

**Theorem 1.2 (Strict comparison for unequal centered coordinates).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same interval constraint, b ≠ 0 makes the bound strict. The difference of the two powers is at least (14/3)(a²)⁴(b²)², which is positive when b ≠ 0.

**Theorem 1.3 (One-bit noise on a nonnegative pair).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For λ² = 2/3 and nonnegative x and y, the cube of the output fourth moment is at most the fourth power of the input third moment. Both moments take the mean of the corresponding two powers. Setting a = (x + y)/2 and b = (x − y)/2 gives the centered comparison.

**Theorem 1.4 (Strict comparison for a nonconstant pair).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses, x ≠ y makes the cube of the output fourth moment strictly smaller than the fourth power of the input third moment.

**Theorem 1.5 (Projection weight bound).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.rank_one_rank_two_weighted_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.rank_one_rank_two_weighted_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose 0 ≤ β ≤ α, α + β = 1, f₀ ≤ 1, f₀ + f₁ ≤ 4, 1 ≤ f₃ + f₄, 0 ≤ f₄, and the five real coordinates sum to 8. The sum with coefficients α⁴, α³β, α²β², αβ³ and β⁴ is at most α. Summation by parts uses the successive prefix upper bounds 1, 4, 7 and 8 and the exact total 8.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_le`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_moment_lt`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_le`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.bernoulli_noise_moment_lt`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointFiniteArithmetic.rank_one_rank_two_weighted_le`
