# Two Hopf–Stiefel obstructions

## Abstract

Bilinear product zeros in two dimension triples used in the five-by-five spectrum bound.

**Theorem 1.1 (Three and five input dimensions, six output dimensions).**

Lean statement: `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_3_5_6`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_3_5_6` (`✓ std3`). ∎

*Citation.* Heinz Hopf (1940). *Ein topologischer Beitrag zur reellen Algebra*. DOI: [10.1007/BF01378062](https://doi.org/10.1007/BF01378062). URL: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hopf4.pdf#page=4>.

*Commentary.*

For every real bilinear map from ℝ³ × ℝ⁵ to ℝ⁶, there are nonzero vectors in the two inputs whose image under the map is zero.

If no such pair exists, normalizing the nonzero outputs gives a map from S² × S⁴ to S⁵ that is odd in each input. The singular shuffle combines the two antipodal chain sequences over the field with two elements. The odd coefficient 15 gives a chain sequence of length six with a single point in degree zero. The sphere S⁵ excludes this sequence.

**Theorem 1.2 (Four and five input dimensions, seven output dimensions).**

Lean statement: `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_4_5_7`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_4_5_7` (`✓ std3`). ∎

*Citation.* Heinz Hopf (1940). *Ein topologischer Beitrag zur reellen Algebra*. DOI: [10.1007/BF01378062](https://doi.org/10.1007/BF01378062). URL: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hopf4.pdf#page=4>.

*Commentary.*

For every real bilinear map from ℝ⁴ × ℝ⁵ to ℝ⁷, there are nonzero vectors in the two inputs whose image under the map is zero.

If no such pair exists, the normalized map from S³ × S⁴ to S⁶ is odd in each input. In the shuffle of the two antipodal chain sequences, the coefficient 35 is odd. It gives a chain sequence of length seven with a single point in degree zero. The sphere S⁶ excludes this sequence.

## References

- Truth anchor: `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_3_5_6`
- Truth anchor: `D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_4_5_7`
- Dependency: [D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct](../../HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct.md)
- Dependency: [D5/S3/Topology/Antipodal/PairedSphereChains](PairedSphereChains.md)
- Dependency: [D5/S3/Topology/SphereHomologyAllDegrees](../SphereHomologyAllDegrees.md)
