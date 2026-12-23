# A vanishing moving smooth head

## Abstract

The logarithmic smooth count contributes a vanishing square mean at square-root height.

**Theorem 1.1 (MainDensity square intervalIntegrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.mainDensity_square_intervalIntegrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.mainDensity_square_intervalIntegrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every U>0, the square of the logarithmic main density is interval integrable from zero to U.

**Theorem 1.2 (Integral mainDensity square).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.integral_mainDensity_square`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.integral_mainDensity_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every U>0, the integral from zero to U of mainDensity(t) squared is U/(4 pi squared) times ((log(U/(2 pi))-1) squared+1).

**Definition 1.3 (SmoothAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real t the smooth complex amplitude is a(t) times the real main density at t.

**Theorem 1.4 (Measurable smoothAmplitude).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.measurable_smoothAmplitude`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.measurable_smoothAmplitude` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The smooth complex amplitude is measurable on the real line.

**Theorem 1.5 (SmoothAmplitude weighted sq).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude_weighted_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude_weighted_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t, D(t) times the squared norm of the smooth amplitude equals mainDensity(t) squared.

**Theorem 1.6 (SmoothHead meanSquare bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothHead_meanSquare_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothHead_meanSquare_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every U>0 and natural N, the square mean of J(U) is at most 2U/(pi N) times ((log(U/(2 pi))-1) squared+1). The statement includes N=0 under real division by zero and the empty-sum convention.

**Theorem 1.7 (Tendsto smoothHead meanNorm sqrt).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.tendsto_smoothHead_meanNorm_sqrt`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Smooth.tendsto_smoothHead_meanNorm_sqrt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root mean square of J(sqrt(N)) tends to zero as the natural sample size N tends to infinity.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.integral_mainDensity_square`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.mainDensity_square_intervalIntegrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.measurable_smoothAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothAmplitude_weighted_sq`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.smoothHead_meanSquare_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Smooth.tendsto_smoothHead_meanNorm_sqrt`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Density](Density.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Discrepancy](Discrepancy.md)
