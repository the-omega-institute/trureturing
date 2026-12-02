# Two Poisson energy identities for shifted xi

## Abstract

Poisson energy of the shifted completed-zeta quotient

**Theorem 1.1 (Strict modulus bound in the upper half-plane).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one` (`✓ std3`). ∎

*Citation.* Jonathan Sondow and Cristian Dumitrescu (2010). *A monotonicity property of Riemann's xi function and a reformulation of the Riemann hypothesis*. DOI: [10.1007/s10998-010-1037-3](https://doi.org/10.1007/s10998-010-1037-3). URL: <https://arxiv.org/pdf/1005.1104v1>.

*Commentary.*

For every positive ε and every complex z with Im z > 0, the shifted completed-zeta quotient has modulus strictly less than one.

Sondow and Dumitrescu's Theorem 1 and Corollary 1 give this comparison after reflection to the right of the critical line. The two arguments have the same imaginary coordinate and distances |Im z − ε| and Im z + ε from the line. If the smaller distance is zero, continuity and a comparison at an intermediate distance give the strict inequality. Lean proves the bound by comparing the paired Hadamard factors.

**Theorem 1.2 (Energy on the real boundary).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_boundary_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_boundary_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sheldon Axler, Paul Bourdon, and Wade Ramey (2001). *Harmonic Function Theory*. URL: <https://www.axler.net/HFT.pdf#page=153>.

*Commentary.*

Let ε and a be positive real numbers. Write Ξ(z) = ξ(1/2 + iz) and Bε(z) = Ξ(z − iε)/Ξ(z + iε). The functional equation identifies Bε with the shifted xi scattering quotient. Against the centered Cauchy probability measure of scale a, the integral of |1 − Bε(t)|² over real t is 2(1 − Re Bε(ia)).

The frozen theorem `D5/S3/Zeros/GRH.riemannHypothesis` places all zeros of Ξ on the real axis. The denominator is therefore nonzero for Im z > −ε, where the quotient is holomorphic. Each paired factor has modulus at most one in the closed upper half-plane. For Im z > 0, fix one positive zero ordinate and one copy in its multiplicity fiber. Every finite product containing that copy is bounded by its strictly smaller modulus, which bounds the limit as well. Reflection gives unit modulus for real z and makes the Poisson defect integral vanish.

**Theorem 1.3 (Energy on the line at shift height).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_interior_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_interior_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sheldon Axler, Paul Bourdon, and Wade Ramey (2001). *Harmonic Function Theory*. URL: <https://www.axler.net/HFT.pdf#page=153>.

*Commentary.*

For the same positive ε and a, integrate |1 − Bε(t + iε)|² against the centered Cauchy law of scale a. This equals 2(1 − Re Bε(i(a + ε))) minus the integral, under the same law, of one minus the product over all signed ordinates γ of (t − γ)²/((t − γ)² + 4ε²), with each ordinate repeated by its analytic multiplicity.

The product of squared moduli of the paired complex factors converges to the squared modulus of Bε(t + iε). Reflection reindexes the negative ordinates and preserves the multiplicity fibers. Each signed factor belongs to [0, 1], so its finite products decrease under inclusion and have a limit. Regrouping the positive and reflected negative factors identifies that limit with the paired product, including when a factor is zero.

The identities hold for fixed positive ε. Passing to ε tending to zero and removing the completion factor in the Möbius error require additional estimates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_boundary_energy`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_interior_energy`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy](HalfPlanePoissonEnergy.md)
- Dependency: [D5/S3/Weil/Scattering/FiniteScatteringCascade](../../Weil/Scattering/FiniteScatteringCascade.md)
- Dependency: [D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData](../../Weil/ZeroData/UnconditionalCanonicalZeroData.md)
- Dependency: [D5/S3/Weil/ZetaBridge/ConvolutionSquareCriticalLine](../../Weil/ZetaBridge/ConvolutionSquareCriticalLine.md)
- Dependency: [D5/S3/Zeros/ActualZeroGeometry](../../Zeros/ActualZeroGeometry.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
- Dependency: [D5/S3/Zeros/Resolvent/XiSquareExteriorRemainder](../../Zeros/Resolvent/XiSquareExteriorRemainder.md)
- Dependency: [D5/S3/Zeros/Symmetry/ZetaConjugationCovariance](../../Zeros/Symmetry/ZetaConjugationCovariance.md)
