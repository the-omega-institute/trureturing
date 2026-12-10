# Exact rational child dimensions of the tetrahedral table

## Abstract

Exact rational child dimensions of the tetrahedral table

**Theorem 1.1 (The tetrahedral probabilities have denominator 96).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.target_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.target_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four relation classes have integral weights 3, 0, 1 and 2. Dividing each weight by 96 gives its cell probability in the tetrahedral table.

**Theorem 1.2 (The Gaussian-rational minimum is two).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.gaussian_rational_tetrahedral_exact_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.gaussian_rational_tetrahedral_exact_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With one level, the same-sign off-diagonal cell divided by the diagonal cell would give a Gaussian-rational norm of one third. Reduction modulo three and descent forbid that norm. At two levels, the complex representation of the quaternion columns gives a positive trace-one Gram matrix on the eight parent labels. The four classes of squared block norms give the required tetrahedral table. [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1518)

**Theorem 1.3 (Two real-rational levels cannot realize the tetrahedral table).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_two_level_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_two_level_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational support has dimension at most four. The compressed parent projectors yield three anticommuting axes with zero first moments and equal positive second moments. A common block with all three axes active forces a rational sum of two squares to equal one third. In the remaining case, a rank-two axis gives a singular cross block and a rational eigenvalue of the corresponding diagonal block. The same forbidden ratio follows.

**Theorem 1.4 (The real-rational minimum is three).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_rational_tetrahedral_exact_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_rational_tetrahedral_exact_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace condition excludes a zero-dimensional input. A padded one-level input would realize the table with two levels, which the support obstruction excludes. The construction at three levels uses the six edges of the tetrahedron. Each parent takes the three edges through its vertex or the complement, with the sign choosing the set of rows.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.gaussian_rational_tetrahedral_exact_cost`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_rational_tetrahedral_exact_cost`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.real_two_level_obstruction`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational.target_weights`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](../DensityReading.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower](GaussianTetrahedralLower.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance](RationalDistance.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/RankTwoAxisObstruction](TetrahedralRational/RankTwoAxisObstruction.md)
- Dependency: [D5/S3/Quantum/Gauge/FiniteSpectralTripleSM](../../../Gauge/FiniteSpectralTripleSM.md)
