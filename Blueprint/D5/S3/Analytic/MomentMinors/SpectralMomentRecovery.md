# Spectral moment recovery from local power and curvature

## Abstract

Local power and coalescence curvature identify a moment-determinate law up to reflection.

**Definition 1.1 (The ordinary Hamburger moments).**

Lean statement: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moment`

*Formalization.* `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integrate the natural powers of the real spectral variable against the law.

**Definition 1.2 (Moment determinacy).**

Lean statement: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.MomentDeterminate`

*Formalization.* `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.MomentDeterminate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A law is moment-determinate if every Borel probability law with all absolute moments and the same ordinary moments equals it.

**Definition 1.3 (The spectral power).**

Lean statement: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.power`

*Formalization.* `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.power` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the squared modulus of the characteristic function.

**Definition 1.4 (The centered coalescence curvature).**

Lean statement: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.coalescenceCurvature`

*Formalization.* `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.coalescenceCurvature` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply one minus the power by the centered second moment, then subtract the squared modulus of the characteristic-function derivative.

**Theorem 1.5 (Recovery of the moments and the law up to reflection).**

Lean statement: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moments_and_law_eq_or_reflected`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moments_and_law_eq_or_reflected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let two centered real probability laws have all absolute moments. If their powers and coalescence curvatures agree near zero, either every ordinary moment agrees or every moment agrees after reflecting one of the laws. If one law is moment-determinate, the same alternative gives equality of laws.

The second derivative of power at zero recovers the variance. The common curvature then yields equality of the powers of the characteristic-function derivatives. The real part of the derivative times the conjugate of the characteristic function is half the derivative of power. Therefore the square of the imaginary part is fixed by the data.

The product of the difference and sum of the two imaginary parts vanishes near zero. If neither factor has all derivatives zero at zero, choose each factor's least nonzero derivative order. At the sum of these orders, Leibniz's formula has one nonzero term, contradicting local vanishing. Choose the resulting single reflection sign. The characteristic function multiplied by its complex coefficient equals its derivative multiplied by the power. The power takes value one at zero, so differentiation determines the next derivative from derivatives already recovered. Characteristic-function derivatives at zero are powers of the imaginary unit times the moments.

The result uses exact observations in a neighborhood of zero. In the scalar determinantal occupation model, the two-point determinant gives one minus the power, and the three-point coalescence limit gives the stated curvature. A Fourier parameter with a factor of two pi rescales the lag. Moment determinacy is sufficient for identifying the law, while all moments alone suffice for recovering the moment sequence.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.MomentDeterminate`
- Truth anchor: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.coalescenceCurvature`
- Truth anchor: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moment`
- Truth anchor: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.moments_and_law_eq_or_reflected`
- Truth anchor: `D5/S3/Analytic/MomentMinors/SpectralMomentRecovery.power`
