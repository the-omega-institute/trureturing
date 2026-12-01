# Rounding and Truncation of Sparse Mangoldt Samples

## Abstract

Rounding the dyadic labels and cutting off the Mangoldt series give explicit error bounds.

**Theorem 1.1 (Dyadic interval and rounding error).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.rounded_interval_error`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.rounded_interval_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural j and each of its j+1 affine cosine nodes tᵢ, put N = 2ʲ, xᵢ = Ntᵢ and rᵢ = floor(xᵢ+1/2). Then N ≤ rᵢ ≤ 2N and |rᵢ−xᵢ| ≤ 1/2.

The cosine bound places xᵢ in [N,2N]. The floor inequalities then give the interval and the absolute error.

**Theorem 1.2 (Exponential tail of the finite observation).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.truncation_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.truncation_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural j and node i, let N = 2ʲ and m = j+1. The full centered exponential sum at rᵢ minus the finite centered sample through 2Nm² is nonnegative and at most 72Nm exp(−m²/2). It is also at most 72m.

Each omitted term has n > 2Nm². Since rᵢ ≤ 2N, split its exponential majorant into two factors exp(−n/(4N)). One is at most exp(−m²/2). In the other, Λ(n) ≤ log N+n/N leads to the geometric majorant with coefficient log N+8 and ratio exp(−1/(8N)). Its sum is at most (log N+8)(1+8N) ≤ 72Nm. Finally, j log 2 ≤ m²/2 gives N exp(−m²/2) ≤ 1. https://github.com/the-omega-institute/trureturing-requests/issues/961

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.rounded_interval_error`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding.truncation_gap`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples](../SparseMangoldtSamples.md)
