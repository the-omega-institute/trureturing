# Simultaneous coordinate compression of ternary sections

## Abstract

Compression preserves all three sizes and weakly decreases the horizontal and transverse losses.

**Theorem 1.1 (The sum of the coordinate losses).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.basisLoss_eq_sum_axes`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.basisLoss_eq_sum_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a finite set in a ternary coordinate grid, its basis loss is the sum of its directed shift losses along the standard coordinate vectors.

**Theorem 1.2 (Simultaneous compression to downsets).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.exists_coordinateDownsets`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.exists_coordinateDownsets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For any three sections, a common sequence of coordinate compressions makes each section a downset in the coordinate representatives 0, 1 and 2. Each section keeps its size, each coordinate loss of each section weakly decreases, and every pairwise section intersection weakly increases. The transverse loss weakly decreases. Among all finite sequences of common compressions, the resulting triple minimizes the sum of coordinate weights.

**Theorem 1.3 (The horizontal loss of a product set).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.sum_axisLoss_productSections`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.sum_axisLoss_productSections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a subset of a ternary coordinate grid times ℤ/3ℤ, the loss of a horizontal coordinate shift is the sum of that coordinate loss across its three sections.

**Theorem 1.4 (The transverse loss of a product set).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.transverseLoss_productSections`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.transverseLoss_productSections` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

For a subset of a ternary coordinate grid times ℤ/3ℤ, its cyclic section loss equals the directed loss of the unit shift in the last factor.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.basisLoss_eq_sum_axes`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.exists_coordinateDownsets`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.sum_axisLoss_productSections`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression.transverseLoss_productSections`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy](../JohnsonRaviTwentyFourToTwentySeven/FiberOccupancy.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression](../JohnsonRaviTwentyTwoThree/AxisCompression.md)
