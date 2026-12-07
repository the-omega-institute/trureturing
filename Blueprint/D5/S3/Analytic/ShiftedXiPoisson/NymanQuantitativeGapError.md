# The leading error and its dependence on relative gaps

## Abstract

Quantitative error of finite-gap compensation

**Theorem 1.1 (A quadratic remainder uniform in the gap ratios).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.finite_gap_error_quadratic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.finite_gap_error_quadratic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix n = k+3 and a positive number L of gaps. Write C for the collapsed coefficient and I for the finite-gap compensated integral at zero depth, each including the factor 4/π. The quantity 2 times the binomial coefficient choosing L from n+L−1 times the gap mass, minus C−I, lies between zero and twice the coefficient choosing L+1 from n+L times the sum of squared gaps.

The gap mass is 2/π times the integral of one minus the gap product. The product defect is bounded by the sum of the individual defects. Multiplication by u² removes the inverse-quadratic bound on this sum. The change of the positive Taylor remainder from its value at zero carries a factor u²/(1+u²). Combining the two estimates leaves the integrable profile 1/(1+u²). Pascal summation gives the two constants. The bound includes coincident and zero coordinates. It uses zero evaluation depth and a fixed number of gaps.

**Theorem 1.2 (Absolute convergence and scaling of the gap mass).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_properties`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

On the open positive half-line the product defect is integrable. It dominates every individual defect and is bounded by their sum. Integrating each scaled Cauchy profile gives the absolute gap after normalization. Dilation by the absolute value of a nonzero scale gives degree-one homogeneity. The zero scaling gives zero mass.

**Theorem 1.3 (Two gaps with an explicit shape dependence).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_two`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For two nonnegative gaps a and b with positive sum, the normalized mass is (a²+ab+b²)/(a+b). Expansion of the product defect gives the two individual masses minus a cross term. The cross term is ab/(a+b), using the product integral for distinct positive gaps, the second inverse-quadratic moment at a repeated gap, and direct cancellation at a zero gap. Equal total gap length can therefore yield different first-order coefficients.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.finite_gap_error_quadratic_bound`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_properties`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError.gap_defect_mass_two`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation](NymanMultipleGapCompensation.md)
- Dependency: [D5/S3/Factorization/JordanCototientRecordLimitInfinity](../../Factorization/JordanCototientRecordLimitInfinity.md)
