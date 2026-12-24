# Eventual Fibonacci growth

## Abstract

For each positive base below the golden ratio and each fixed coefficient, the shifted Fibonacci number eventually exceeds the resulting exponential.

**Theorem 1.1 (Eventual bound for the shifted Fibonacci sequence).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.eventually_mul_pow_lt_fib_sub_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.eventually_mul_pow_lt_fib_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real C and every real b with 0 < b < φ, there is a natural threshold M ≥ 3 such that C bᴺ < F(N − 1) for every N ≥ M. The golden-ratio identity bounds φ raised to N − 3 by the shifted Fibonacci term. The tournament proof can then choose an odd order above the threshold.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.eventually_mul_pow_lt_fib_sub_one`
