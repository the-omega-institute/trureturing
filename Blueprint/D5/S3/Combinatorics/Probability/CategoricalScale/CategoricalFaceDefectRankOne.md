# Rank-one actual face period and minor compatibility

## Abstract

CategoricalFaceDefectRankOne

A rank-one free image and its exact signed residual period impose additional constraints on the original intrinsic determinant panels. Cross multiplication in a genuine integral basis proves divisibility of every literal free column. At one excess forced coordinate, a full panel either uses a free column or consists of all forced columns, whose reduced row map is onto modulo the signed period.

**Theorem 1.1 (The rank-one period divides each free entry).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_period_divides_free_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_period_divides_free_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual free-coordinate matrix of integral image rank one, its exact positive signed residual period divides every literal entry of each free column. A signed lift at the period and cross multiplication produce signed lifts at the entries of its free image basis; the period property gives their divisibility.

**Theorem 1.2 (One-excess rank-one period compatibility).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_exact_cap_period_compatibility`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_exact_cap_period_compatibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the actual free image has rank one, the forced-coordinate count equals the original row rank, and the intrinsic row map is surjective, every positive attained full-minor magnitude is either a multiple of the signed period or coprime to it. In particular the exact maximal determinant cap has this property. The sharp intrinsic construction in the accompanying mathematical result is not asserted as a formalized converse here.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_exact_cap_period_compatibility`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFaceDefectRankOne.rank_one_period_divides_free_entries`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod](../CategoricalFaceDefectPeriod.md)
