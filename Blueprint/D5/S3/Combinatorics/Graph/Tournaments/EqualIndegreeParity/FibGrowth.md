# Fibonacci growth along odd orders

## Abstract

At some odd order, the shifted Fibonacci number beats every fixed multiple of a smaller positive exponential.

**Theorem 1.1 (Shifted Fibonacci growth at an odd order).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.exists_odd_mul_pow_lt_fib_sub_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.exists_odd_mul_pow_lt_fib_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real C and every real b with 0 < b < φ, some odd natural N ≥ 3 satisfies C bᴺ < F(N − 1). The golden-ratio identity bounds φ raised to N − 3 by the shifted Fibonacci term. The larger base eventually dominates, so an odd witness can be chosen.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.exists_odd_mul_pow_lt_fib_sub_one`
