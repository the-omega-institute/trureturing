# Complementary WSS harmonic determinant

## Abstract

The complementary parity rational harmonic determinant is nonsingular on every finite positive index set.

**Definition 1.1 (Literal parity-indexed interval).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.J`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.J` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural u, use the integer interval from 1−u to u inclusive and filter the residue parity specified by u and an offset. The two offsets zero and one are used for the beta and alpha-prime sums respectively.

**Definition 1.2 (Exact finite reciprocal-power sums).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.S`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.S` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rational sum takes the reciprocal of the absolute distance from a rational center, raised to the specified power. The companion uses beta=1/3 with same parity and alpha-prime=2/5 with opposite parity.

**Theorem 1.3 (Exact companion first-power increment).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.D_step_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.D_step_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding two to u appends two terms of each parity-restricted sum. Their difference is the exact rational expression with numerator 2·(64/225)·(u+1) and denominator the product of (u+1)^2−4/9 and (u+1)^2−4/25.

**Theorem 1.4 (Strictly negative odd diagonal).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.odd_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.odd_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual second-power difference D(u,2) is at most −9/4 for odd u, by a finite reciprocal-square bound and the zero-index term in the opposite-parity sum.

**Theorem 1.5 (Strictly positive even diagonal).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.even_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.even_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual second-power difference D(u,2) is at least 4 for every positive even u, by the complementary zero-index and reciprocal-square bounds.

**Theorem 1.6 (Strict arbitrary same-parity row dominance).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_row_dominance`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_row_dominance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On every finite set of positive indices distinct from a and having its parity, the sum of absolute normalized off-diagonal entries is strictly smaller than the absolute normalized diagonal. This follows from the exact increment, its telescoping bound and a finite reciprocal-square sum bound.

**Theorem 1.7 (Trivial kernel of the mixed signed matrix).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_kernel_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_kernel_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Partition the indices into odd and even sets. For a vector in the kernel, the two signed principal quadratic forms agree because their cross terms agree by symmetry. One is strictly negative on nonzero odd vectors and the other strictly positive on nonzero even vectors. Hence every component vanishes.

**Definition 1.8 (The literal complementary harmonic matrix).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.companionMatrix`

*Formalization.* `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.companionMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The diagonal is D(a,2); distinct indices have entry 2a(D(a,1)−D(b,1))/(b²−a²). It is the unnormalized companion determinant in the density-improvement argument.

**Theorem 1.9 (Complete finite nonsingularity).**

Lean statement: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_companion_nonsingular`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_companion_nonsingular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual companion matrix indexed by a finite positive natural set has nonzero rational determinant. The proof uses no generic-invertibility hypothesis. This establishes the nonsingularity component of the complementary determinant extension to Nishibuchi arXiv:2612.24870v2. The prime-distribution and modular rank estimates are separate results in the written density proof, not premises of this Lean theorem.

## References

- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.D_step_exact`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.J`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.S`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_companion_nonsingular`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_kernel_trivial`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.actual_row_dominance`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.companionMatrix`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.even_diagonal`
- Truth anchor: `D5/S3/Arith/Primes/WSS/ComplementaryDeterminant.odd_diagonal`
