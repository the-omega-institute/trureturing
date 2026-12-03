# Sparse Mangoldt Observation Counts

## Abstract

The source labels determine the exact dyadic count and the support of the logarithmic boxes.

**Theorem 1.1 (Exact count through a power of two).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_dyadic_count`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_dyadic_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The slot indexed by (k,i) uses block j = k+1 and the original cosine node i in Fin(j+1). Each of the j+1 real labels is strictly between 2ʲ and 2ʲ⁺¹. For every J ≥ 0 the inclusive cutoff 2^(J+1) therefore contains the slots of blocks 1 through J, a total of J(J+3)/2. At the cutoff 2 this total is zero.

**Theorem 1.2 (Enumeration and the logarithm bound).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real X, the finite enumeration contains a slot exactly when its real label is at most X. For X ≥ 2, its cardinality is at most 2(log X/log 2)². A slot from block j can contribute only if 2ʲ ≤ floor(X). With L = log X/log 2 ≥ 1, counting all these candidate blocks gives the upper bound L(L+3)/2 ≤ 2L².

Each slot specifies one finite Mangoldt observation. Slots are counted separately when their rounded arguments coincide.

**Theorem 1.3 (Local finiteness and two active blocks).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.box_support`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.box_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real label x the closed logarithmic box is [log x, log x + log 2]. Any box meeting the neighborhood (−∞, u+1) has x ≤ exp(u+1), so only finitely many boxes meet this neighborhood.

The active slots at u have log x in the closed interval [u−log 2, u], including both endpoints. A label in block j has logarithm strictly between j log 2 and (j+1) log 2. Two blocks whose indices differ by at least two thus supply logarithms more than log 2 apart. The active slots come from at most two consecutive blocks. https://github.com/the-omega-institute/trureturing-requests/issues/961

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.box_support`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_dyadic_count`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/ObservationCount.slotsThrough_spec`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples](../SparseMangoldtSamples.md)
