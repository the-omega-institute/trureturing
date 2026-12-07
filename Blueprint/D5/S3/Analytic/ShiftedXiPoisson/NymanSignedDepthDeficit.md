# Signed correction at a repeated maximal depth rate

## Abstract

The first correction to the normalized depth remainder is determined by a tail moment and a spectral term.

**Theorem 1.1 (Uniform signed depth deficit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit.normalizedRemainder_signed_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit.normalizedRemainder_signed_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix b > 0, a finite tail of rates in [0, b), and an integer m ≥ 1. The depth list D contains m + 1 copies of b and the given tail, in any order. For the rescaled tail T of rates t/b, let M be the product of 1/(1 − u) over u in T, and let μ be the sum of u/(1 − u) over T. At order n ≥ 0 and spectral argument s ≥ 0, write q = bs/(1 + bs). Normalize the positive remainder by multiplying by 1 + bs and dividing by bⁿ times (n + m choose m). The deficit of that normalized value from M differs from M(μ + q)m/(n + m) by at most C/(n + 1)². One constant C ≥ 0 works for all n, s and permutations D.

At maximal rate one, the deficit for a single unit rate is the omitted zero-spectral tail mass minus the current coefficient at the given spectral argument. Summing the omitted masses over all orders counts each coefficient of order j exactly j + 1 times. The geometric tail recurrence gives total M(1 + μ). The sum of the current coefficients cancels the order-zero spectral boundary except for the contribution that leaves M(μ + q).

For two unit rates, the finite prefix sum of the one-rate deficits plus the order-zero spectral boundary approaches this signed coefficient geometrically, uniformly in the spectral argument. With more unit rates, each prefix sum raises the binomial degree by one. The bounded order-zero terms and summed geometric error have degree at least two lower than that of the leading normalization. The ratio of adjacent binomial weights gives m/(n + m), and the ratio two degrees apart is bounded by a constant times (n + 1)⁻². For an empty tail with two unit rates the signed formula is exact.

In the paired integral, the depth factor uses spectral argument u² and order n + k + 1 for a gap vector with n + 1 coordinates and cutoff k. The deficit is subtracted from M to give the normalized depth factor.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit.normalizedRemainder_signed_deficit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing](NymanCriticalPairing.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth](NymanFiniteGapMovingDepth.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit](NymanUniformDepthDeficit.md)
