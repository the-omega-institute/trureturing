# Equal-height rounding on a maximal chain

## Abstract

Bilinear interpolation of signed interval counts yields an accepted discrete path along each long maximal chain.

**Theorem 1.1 (The long maximal-chain recovery succeeds).**

Lean statement: `D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation.recoverLongChain_of_bilinear`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation.recoverLongChain_of_bilinear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stéphan Thomassé (2026). *Clique Aggregation in Hereditary Graph Classes*. DOI: [10.48550/arXiv.2612.27179](https://doi.org/10.48550/arXiv.2612.27179). URL: <https://arxiv.org/abs/2612.27179v1>.

*Commentary.*

Let p be positive, let the chain have c+1 vertices with c≥(2p+3)p, and let a ranking contain all its vertices. Assume that the Boolean order is irreflexive and transitive, that the chain is increasing, and that it is maximal in the ranking. The direct interval-count recovery returns a height h in [2p+2, ranking length), an accepted path of p steps, and the prescribed union of padded intervals and endpoints. Every chain vertex belongs to this union.

Extend the signed count table by bilinear interpolation on each cell. Transitivity gives monotonicity of the counts under interval inclusion, and the interpolation is nondecreasing in the right endpoint. Swapping endpoints negates the interpolated value, so right-endpoint monotonicity makes the interpolation nonincreasing in the left endpoint. Together these properties give monotonicity under interval inclusion. The interpolation is continuous on the square over [0,c], so with c≥0 and p>0 the equal-height theorem supplies a division of [0,c] into p pieces. One piece contains enough chain indices to force common height at least 2p+2. Adjacent vertices have empty open interval by maximality. Positive height therefore prevents the rounded cuts from crossing. The floor and ceiling counts bracket the height, which can then be rounded upward to an admissible integer. [Section 6](https://arxiv.org/html/2612.27179v1#S6)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation.recoverLongChain_of_bilinear`
- Dependency: [D5/S3/Analysis/IntervalDivision/EqualHeight](../../../Analysis/IntervalDivision/EqualHeight.md)
- Dependency: [D5/S3/Combinatorics/Graph/Comparability/RoundedCuts](RoundedCuts.md)
