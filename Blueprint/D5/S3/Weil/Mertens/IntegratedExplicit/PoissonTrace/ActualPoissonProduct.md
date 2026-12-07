# Prime-power jumps with product weights

## Abstract

With two or more positive Poisson spectral factors the prime-power corners occur in a higher derivative.

**Definition 1.1 (Product weights on one zero occurrence).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.productTrace`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.productTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the inverse factors 1/(r + gamma^2) for a positive squared width r and a list of further positive squared widths. Apply the product to each signed zeta zero occurrence with its analytic multiplicity before summing cos(gamma*t). The list may contain repeated widths.

**Theorem 1.2 (Order, sign, and location of the corners).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.primePowerJumps`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.primePowerJumps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robert Polak (2026). *A Finite Computer-Assisted Verification of Robin's Inequality via Colossally Abundant Profiles, with Exact Prime-Power Residual Dynamics*. DOI: [10.5281/zenodo.21808589](https://doi.org/10.5281/zenodo.21808589). URL: <https://doi.org/10.5281/zenodo.21808589>.

*Commentary.*

With m factors the trace has 2(m-1) continuous derivatives on the real line. On the positive half-line that last derivative is differentiable precisely away from log(q) for prime powers q. Both one-sided slopes exist at log(q). The right slope minus the left is (-1)^(m-1) Lambda(q)/sqrt(q).

A summable single-width resolvent bounds the differentiated series uniformly through order 2(m-1). At the highest order, each extra factor of squared width a contributes gamma^2/(a + gamma^2). For x = gamma^2, x times one minus the product of these ratios is bounded by the sum of their squared widths. This gives a differentiable correction to the signed single-width trace. The slopes of the correction cancel in the right-minus-left difference. `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers`

The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH places the actual zero occurrences on the critical line. The declaration actual_cosine_hasSum uses this placement for the arithmetic width-one-half baseline in the single-width classifier. Polak's equations (8.4) and (8.12) give the width-one-half single-factor jump.

The derivative of order 2(m-1) and its one-sided slopes refer to the complete unnormalized population trace. Finite spectral truncation and sampled derivatives require their own error bounds.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.primePowerJumps`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct.productTrace`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers](ActualPoissonPrimePowers.md)
- Narrative reference: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers](ActualPoissonPrimePowers.md)
