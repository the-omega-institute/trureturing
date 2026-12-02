# Forward hockey-stick integrals for supported references

## Abstract

The forward hockey-stick formula for supported positive pairs and its entropy-loss identity.

**Theorem 1.1 (The supported trace-log pairing).**

Lean statement: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_eq_umegaki_of_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_eq_umegaki_of_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Péter E. Frenkel (2023). *Integral formula for quantum relative entropy implies data processing inequality*. DOI: [10.22331/q-2023-09-07-1102](https://doi.org/10.22331/q-2023-09-07-1102). URL: <https://arxiv.org/abs/2208.12194>.

*Acknowledgement.* Lukas Schmitt (2026). *Relative entropy representations via tracial joint spectral measures*. URL: <https://arxiv.org/abs/2609.12547>.

*Commentary.*

Let A and B be finite positive semidefinite matrices of the same size. Assume every vector killed by B is killed by A. Write E(s) for the real trace of the positive part of A−sB. The functions (E(s)−Tr(A−sB))/s on (0,1) and E(s)/s on (1,∞) are integrable. Their integrals plus Tr(A−B) give the real trace of A(log A−log B).

Add the orthogonal kernel projection K to B. This replaces the zero eigenvalues by one. The finite logarithm is preserved since the real logarithm evaluates to zero at both zero and one in this calculus. For s≥0, sK is orthogonal to the positive part of A−sB, so it changes only the negative part. The left integrand gains the constant Tr K. Its integral cancels the change in the trace correction.

**Theorem 1.2 (Entropy loss under a positive trace-preserving map).**

Lean statement: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.relativeEntropyLoss_eq_integral_helstromGapDensity_of_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.relativeEntropyLoss_eq_integral_helstromGapDensity_of_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let T be a positive trace-preserving complex-linear map between finite matrix spaces, and let A,B be positive semidefinite. Assume ker B lies in ker A and ker T(B) lies in ker T(A). The Helstrom gap density is the difference of the pencil trace norms divided by 2s. Trace preservation identifies it with the forward-profile difference divided by s. This density is integrable on (0,∞), and its integral equals the input trace-log pairing minus the output trace-log pairing. Trace preservation cancels both trace corrections.

**Theorem 1.3 (Support-aware relative entropy loss for quantum channels).**

Lean statement: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_loss_channel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_loss_channel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take finite density states ρ and σ with the support of ρ contained in the support of σ. The channel preserves support inclusion. The finite relative entropy of the input pair minus that of the output pair equals the integral on (0,∞) of the input forward profile minus the output forward profile, divided by s. The integrand is integrable.

## References

- Truth anchor: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_eq_umegaki_of_support`
- Truth anchor: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.integral_forwardProfile_loss_channel`
- Truth anchor: `D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported.relativeEntropyLoss_eq_integral_helstromGapDensity_of_support`
- Dependency: [D5/S3/Quantum/Divergence/CanonicalRelativeModularModel](../CanonicalRelativeModularModel.md)
- Dependency: [D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral](../ForwardHockeyStickIntegral.md)
- Dependency: [D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalHelstromDensity](../../Recovery/DefectMoments/PetzPhysicalHelstromDensity.md)
