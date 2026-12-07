# Poisson energy at general observation height

## Abstract

Poisson energy of the actual shifted xi quotient at general observation height

**Theorem 1.1 (Energy at general observation height).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sheldon Axler, Paul Bourdon, and Wade Ramey (2001). *Harmonic Function Theory*. URL: <https://www.axler.net/HFT.pdf#page=153>.

*Commentary.*

Let the shift ε and the observation height y be nonnegative with y + ε > 0. Integrate |1 − Bε(t + iy)|² against the centered Cauchy measure of scale a ≥ 0. The result equals 2(1 − Re Bε(i(a + y))) minus the integral of one minus the signed zero product against the same measure. At each distinct signed ordinate γ, the product repeats the factor ((t − γ)² + (y − ε)²)/((t − γ)² + (y + ε)²) according to its analytic multiplicity. At a = 0 the centered Cauchy measure is Dirac at zero.

The frozen theorem `D5/S3/Zeros/GRH.riemannHypothesis` places the centered zeros on the real axis and keeps the denominator nonzero throughout the shifted closed upper half-plane. Reflection matches the positive and negative zeros with equal multiplicities. The signed factors lie in [0, 1], so their finite products decrease under inclusion and converge even when a factor vanishes. Pairing them gives the squared modulus of the actual quotient. At positive scale apply the Poisson identity to the height-translated quotient. At zero scale the Dirac measure evaluates both integrals at zero.

The conditions include the real boundary y = 0 with ε > 0 and the zero-shift case ε = 0 with y > 0.

**Theorem 1.2 (Uniform first-order energy across observation heights).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a nonnegative Cauchy scale a. For h > 0 and λ in [0, 1], observe at height λh and use shift (1 − λ)h. The Poisson energy of the shifted quotient's difference from one, divided by h, converges uniformly in λ as h decreases to zero.

For the signed actual ordinates γₙ with multiplicities mₙ, the limit is 4π(1 − λ) times the sum of mₙPₐ(γₙ) minus the sum of Pₐ(γₙ) times the single-zero deficit masses at depth 4λ(1 − λ). The mass at multiplicity m and depth r is the real-line integral of 1 − (1 − r/(1 + u²))^m. At a = 0 the measure is Dirac at zero and P₀ vanishes identically, so the limit is zero.

The frozen theorem `D5/S3/Zeros/GRH.riemannHypothesis` puts all nontrivial zeros on the critical line and gives nonvanishing to its right. The canonical zero enumeration is injective, so the signed real ordinates are distinct. Regroup the signed factors of the general-height Poisson identity by multiplicity, then apply uniform deficit localization. At the anchor, the two arguments of ξ differ from 1/2 + a by (2λ − 1)h and h. The derivative remainder is uniform on those offsets. The center-subtracted resolvent identifies the resulting logarithmic derivative with the Poisson zero mass. At zero scale the quotient expansion uses nonvanishing of ξ at the center (xi_center_nonzero). Reflection gives a zero first derivative there, and the uniform expansion controls the squared pointwise error.

The ratio endpoints give the real boundary and the zero shift. At λ = 1/2, replacing h by 2ε gives the equal-height coefficient in `D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order`. Uniformity holds for each fixed Cauchy scale. An arithmetic Mellin norm comparison needs a separate estimate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy](ActualShiftedXiEnergy.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient](ActualXiInteriorCoefficient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit](SingleZeroDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder](ZeroDeficitFirstOrder.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
- Dependency: [D5/S3/Zeros/Resolvent/ActualXiDictionary](../../Zeros/Resolvent/ActualXiDictionary.md)
- Dependency: [D5/S3/Zeros/Resolvent/XiNormalizedResolvent](../../Zeros/Resolvent/XiNormalizedResolvent.md)
- Dependency: [D5/S3/Zeros/Resolvent/XiSquareExteriorRemainder](../../Zeros/Resolvent/XiSquareExteriorRemainder.md)
