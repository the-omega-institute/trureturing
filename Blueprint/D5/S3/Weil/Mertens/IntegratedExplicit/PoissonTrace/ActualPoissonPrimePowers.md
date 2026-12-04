# Prime-power activations of the complete Poisson trace

## Abstract

At every positive Poisson width the actual zero trace has exact derivative jumps at the logarithms of prime powers.

**Definition 1.1 (The sum of causal responses).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.primePowerResponse`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.primePowerResponse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For width eta and lag t the response is the sum over n of the von Mangoldt weight Lambda(n)/sqrt(n) times sinh(eta*max(0,t-log(n)))/eta. If N exceeds exp(t), every term with index at least N is zero throughout some neighborhood of t.

**Theorem 1.2 (Exact differentiability and jump sizes).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.classify`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robert Polak (2026). *A Finite Computer-Assisted Verification of Robin's Inequality via Colossally Abundant Profiles, with Exact Prime-Power Residual Dynamics*. DOI: [10.5281/zenodo.21808589](https://doi.org/10.5281/zenodo.21808589). URL: <https://doi.org/10.5281/zenodo.21808589>.

*Commentary.*

For every positive width, subtracting the full causal response leaves a smooth function at every positive lag. The trace is differentiable precisely off the logarithms of prime powers. At log(p^k), both one-sided derivatives exist and the right derivative exceeds the left by log(p)/sqrt(p^k).

The complete trace weights each nontrivial zero occurrence of ordinate gamma by 1/(eta^2+gamma^2), retaining both signs and analytic multiplicities. The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH places each occurrence on the critical line, which is the premise used by actual_cosine_hasSum for the arithmetic width-one-half cosine identity. `D5/S3/Weil/Mertens/IntegratedExplicit/ActualKernelGlobalStrictPositivity`

A fixed finite Mangoldt prefix is valid locally. The spectral correction and the difference of causal responses at the two widths each have two continuous derivatives by the estimates in ActualPoissonWidth. Subtracting their resolvent equations leaves a smooth forcing term on each neighborhood, so the background is smooth on the full positive half-line. The two-prime formula on (0,log 4) uses the same width comparison. `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth`

Polak's half-width buffer in equations (8.4) and (8.12) gives the same positive jump for the width-one-half trace. His centered deficit reverses its sign in equation (8.27). The resolvent comparison above gives the jump for every positive width.

At any positive lag, at most one index with nonzero Mangoldt weight can activate. Its causal factor has left derivative zero and right derivative one. Every other factor in the finite prefix is differentiable there. The formulas concern the full unnormalized spectrum at positive lag. In measured means, subtracting the background requires calibration and finite truncation or sampling requires an error bound relative to the full trace.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.classify`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers.primePowerResponse`
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth](ActualPoissonWidth.md)
- Narrative reference: [D5/S3/Weil/Mertens/IntegratedExplicit/ActualKernelGlobalStrictPositivity](../ActualKernelGlobalStrictPositivity.md)
- Narrative reference: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonWidth](ActualPoissonWidth.md)
