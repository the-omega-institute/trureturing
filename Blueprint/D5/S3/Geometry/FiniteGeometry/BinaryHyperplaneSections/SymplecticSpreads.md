# Spreads in four-dimensional binary symplectic geometry

## Abstract

Spreads in four-dimensional binary symplectic geometry.

**Definition 1.1 (Binary spread).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.BinarySpread`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.BinarySpread` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A binary spread partitions the nonzero vectors into projective lines.

**Definition 1.2 (Isotropic line).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.IsotropicLine`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.IsotropicLine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A line is isotropic if its form vanishes on every pair of points on it.

**Theorem 1.3 (Symplectic spreads four not disjoint).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spreads_four_not_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spreads_four_not_disjoint` (`✓ std3`). ∎

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Two totally isotropic spreads of a nondegenerate alternating binary four-space meet. Splitting into two orthogonal nondegenerate two-spaces gives two sets of three nonzero axis points. A spread matches these axis points and its remaining lines are graphs of bijections. Two fixed-point-free permutations of three elements that agree once are equal, which forces a shared line.

**Theorem 1.4 (Symplectic spread parity).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spread_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spread_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The number of nonisotropic lines of any spread of a nondegenerate alternating binary four-space is even. Summing the quadratic refinement by lines equals its total over the point set. In symplectic coordinates, each quadratic monomial is repeated four times, so the total is zero in the binary field.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.BinarySpread`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.IsotropicLine`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spread_parity`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads.symplectic_spreads_four_not_disjoint`
- Dependency: [D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/FocalForms](FocalForms.md)
