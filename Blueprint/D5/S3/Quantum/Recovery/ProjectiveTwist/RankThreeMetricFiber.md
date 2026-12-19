# Determinant roots on the prescribed intensity line

## Abstract

Determinant roots on the prescribed intensity line

**Theorem 1.1 (The actual intensity line has zero, one, or two positive determinant roots).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem takes a normalized chart with the first diagonal fixed to one and a supplied intensity-preserving affine line with nonzero direction. A supplied source ray with nonzero second coordinate forces the off-diagonal direction to be nonzero. The determinant is then a strictly concave quadratic with an explicit center and maximum. The known positive determinant cuts this line in zero, one or two explicitly located metrics. At each root the matrix is positive on every nonzero spinor, and all original intensities remain fixed. Each point has normalized first diagonal.

**Definition 1.2 (An exhaustive intensity parametrization gives the full determinant fiber).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.fullMetricFiberEquiv`

*Formalization.* `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.fullMetricFiberEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If every solution to the prescribed intensity equations lies on the supplied line, the affine map from its determinant roots is a bijection to the full intensity-and-determinant fiber with normalized first diagonal.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.fullMetricFiberEquiv`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk](PivotDisk.md)
