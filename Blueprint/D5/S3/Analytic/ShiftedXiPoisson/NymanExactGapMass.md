# Distinct knots, equal magnitudes and reduction of an unequal pair

## Abstract

Exact finite-gap masses

**Theorem 1.1 (The distinct-knot barycentric formula).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_barycentric_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_barycentric_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For L gaps write x_i for the squared magnitudes. At distinct x_i the normalized mass is the sum of each |p_i| times x_i to the power L−1 times the reciprocal product of the differences x_i−x_j. The numerator of the product deficit is the nodal product minus its highest monomial. Cancellation of the leading coefficients allows the affine residue formula. The individual residues then integrate by the singleton mass law, including a zero knot.

**Theorem 1.2 (The equal-gap mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_equal_gap_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_equal_gap_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For L equal gaps a the mass is |a| times the sum of the central binomial coefficients divided by powers of four, with indices from zero through L−1. The geometric sum expands the unit-gap product deficit. Taking the reciprocal of the spectral variable changes each summand into an inverse-quadratic moment. Degree-one homogeneity gives the formula for every a.

**Theorem 1.3 (Reduction in the presence of an unequal pair).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_reduce_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_reduce_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For squared gaps a² and b² with different values, express the mass containing both as the difference of a² times the mass retaining a and b² times the mass retaining b, divided by a²−b². Both smaller masses retain the entire common tail. The identity holds for the rational products before integration. The common tail may contain any signed, zero or repeated coordinates. The reduction and equal-gap evaluation determine arbitrary finite masses.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_barycentric_sum`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_equal_gap_sum`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_reduce_pair`
- Dependency: [D5/S3/Analytic/Interpolation/PortSpacingReciprocal](../Interpolation/PortSpacingReciprocal.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError](NymanQuantitativeGapError.md)
