# Exact retained child dimension of the rational table

## Abstract

Exact retained child dimension of the rational table

**Theorem 1.1 (Exact retained child dimension of the rational table).**

$$\operatorname{attainableWithChildLevels}\left(\operatorname{p}\left(k\right), h\right) \Leftrightarrow k + 1 \le h$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension.exact_child_dimension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here k and h are natural numbers. The table p(k) is the real cast of rationalTable k. The four-projection family follows Corollary 7.1 of Mančinska, Prakash and Schafhauser. The symmetric projection family attains the rank bound. Orthogonality within each pair recovers complementary projections on the common support in any Gram factorization. [Retained-child derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7427339256) · [Four-projection construction](https://arxiv.org/html/2103.01729#S7)

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension.exact_child_dimension`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](../DensityReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RankLowerBound](RankLowerBound.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/SymmetricFamily](SymmetricFamily.md)
