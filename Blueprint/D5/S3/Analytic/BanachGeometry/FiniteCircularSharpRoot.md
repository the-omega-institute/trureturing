# Sharp bound on subset sums of roots of unity

## Abstract

A consecutive block maximizes the modulus of a root sum at fixed cardinality.

**Theorem 1.1 (Projection onto the argument of the sum).**

$$\left\lVert \sum_{k \in A} \omega^{k} \right\rVert \leq \frac{\sin(\left|A\right|\alpha)}{\sin\alpha}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot.norm_root_subset_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haiying Li, Yijia Zhao, Yongjin Li (2026). *Circular von Neumann–Jordan Constants in Complex Banach Spaces*. DOI: [10.48550/arXiv.2611.29266](https://doi.org/10.48550/arXiv.2611.29266). URL: <https://arxiv.org/abs/2611.29266v1>.

*Commentary.*

Let m ≥ 2, α = π/m, ω = exp(2πi/m) and A be any subset of the indices 0 through m − 1. For s = |A|, round the ideal starting index of the arc centered on the argument of the sum to obtain a consecutive cyclic block of size s. Its projections onto that direction are at least cos(sα), while the complementary projections are at most cos(sα). The exchanged sets have equal size. The resulting projected bound is at most the modulus of the block sum, which is the sine profile. The inequality includes the empty and full subsets.

## References

- Truth anchor: `D5/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot.norm_root_subset_sum_le`
- Dependency: [D5/S3/Analytic/BanachGeometry/FiniteCircularProfile](FiniteCircularProfile.md)
