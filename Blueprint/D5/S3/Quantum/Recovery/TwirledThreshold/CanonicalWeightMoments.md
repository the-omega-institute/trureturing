# Canonical Petz twirling density and exact moments

## Abstract

The canonical Petz twirling density has unit mass, an explicit cosine transform, and second moment one third.

**Definition 1.1 (Canonical twirling density).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.beta0`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.beta0` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real t, define beta0(t) = pi / (2 (cosh(pi t) + 1)). This density is a dilation by one half of the upper-strip Petz weight pi / (cosh(2 pi s) + 1).

**Theorem 1.2 (Exact Fourier cosine transform).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0_mul_cos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0_mul_cos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing variables s = t / 2 reduces the cosine transform of beta0 at frequency omega to the upper-strip Petz cosine transform at 2 omega, yielding 1 when omega = 0 and omega / sinh(omega) otherwise.

**Theorem 1.3 (Unit normalization).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluating the cosine transform at zero frequency gives integral beta0(t) dt = 1.

**Theorem 1.4 (Exact second moment one third).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_sq_mul_beta0`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_sq_mul_beta0` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference quotients 2 (1 - cos(omega t)) / omega^2 converge pointwise to t^2 and are uniformly dominated by t^2. Dominated convergence with the cosine transform reduces the integral of t^2 beta0(t) to the zero-frequency limit of (2 / omega^2) (1 - omega / sinh(omega)), which equals 1 / 3.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.beta0`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_beta0_mul_cos`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/CanonicalWeightMoments.integral_sq_mul_beta0`
- Dependency: [D5/S3/Analytic/PetzStripFiniteSeries](../../../Analytic/PetzStripFiniteSeries.md)
