# Parity corrections and centered Gamma transforms

## Abstract

Parity corrections for triangular character sums

**Definition 1.1 (Even trivial-zero coefficients).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenCoeff`

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each natural n the index k=n+1 contributes the positive coefficient 1/(2k(2k-1)).

**Definition 1.2 (The even trivial-zero tail).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT`

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At logarithmic argument y the complete tail is the sum of 1/(2k(2k-1)) times exp(-2ky), over all positive integers k.

**Theorem 1.3 (Positivity of the even tail).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every term is nonnegative, so the totalized series is nonnegative at every real argument.

**Theorem 1.4 (The exact mass controls the even tail).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_le_mass`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_le_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For y at least zero the even tail is bounded by log(2). The proof uses the coefficient mass log(2), obtained from the digamma series at negative one half and the Gamma recurrence.

**Definition 1.5 (The parity index).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parity`

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complex parity index is zero for an even character and one for an odd character.

**Definition 1.6 (Endpoint and trivial-zero corrections).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection`

*Formalization.* `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For even characters the correction is 1-log(x)+(log(2)-1)/x minus the even tail at log(x). For odd characters it is -1+(log(x)+2-log(2))/x minus the existing trivial tail at log(x) divided by x.

**Theorem 1.7 (The initial endpoint).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_one`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every character the correction at x=1 is zero. The even and odd coefficient masses are respectively log(2) and 1-log(2).

**Theorem 1.8 (Continuity on the logarithmic half-axis).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_continuousOn`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_continuousOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction evaluated at exp(y) is continuous for all y at least zero. Uniform absolute convergence of the complete tails includes the initial endpoint.

**Theorem 1.9 (Exponential damping).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex s with positive real part, exp(-sy) is integrable on the positive real half-axis.

**Theorem 1.10 (The exponential Laplace integral).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integral`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex s with positive real part, the integral of exp(-sy) on the positive real half-axis equals 1/s.

**Theorem 1.11 (Absolute convergence of the correction transform).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete parity correction has an absolutely convergent Laplace transform at every positive damping abscissa. The linear endpoint term is controlled by the damped first moment, and the tails by their coefficient masses.

**Theorem 1.12 (The centered digamma transform).**

Lean statement: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace`

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the vertical line s=2+2 pi i t, for nonzero real t, the transform equals the difference digamma((s+a)/2)-digamma((2+a)/2), divided by 2s(s+1), where a is the parity index. The nonzero frequency assumption keeps the varying digamma argument in the integer complement required by the series interface; exact digamma values evaluate the fixed reference. No pole or endpoint finite part remains in the resulting expression.

## References

- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenCoeff`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_le_mass`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.evenT_nonneg`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integrable`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.exp_integral`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parity`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_continuousOn`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_laplace_integrable`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleExplicitGamma.parityCorrection_one`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane](../Weil/Mertens/IntegratedExplicit/CompleteMangoldtHalfPlane.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/TrivialZeroLaplace](../Weil/Mertens/IntegratedExplicit/TrivialZeroLaplace.md)
