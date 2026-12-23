# Infrared Volterra response

## Abstract

The Volterra response at rate five quarters gives the coefficient for the infrared decay term.

**Theorem 1.1 (Exact response and second-derivative coefficient).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/InfraredVolterraResponse.five_quarters_response`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/InfraredVolterraResponse.five_quarters_response` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For input exp(−5x/4), the existing Volterra resolvent gives the exact response 3/20 − (3/4)exp(−x) + (8/5)exp(−5x/4). The response equality holds for every real endpoint using an oriented interval integral. The causal interval has x≥0.

At proper time t>0, the second derivative of t^(−1/4) is (5/16)t^(−9/4). Multiplying by the response coefficient 8/5 gives (1/2)t^(−9/4). The proof uses the existing Volterra response and differentiates its associated proper-time power.

The infrared experiment supplies the asymptotic analysis of the causal operator and uses this exact coefficient for its leading decay term. [Compatible decay on the infrared radiation background](https://github.com/the-omega-institute/trureturing-experiments/pull/3153)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/InfraredVolterraResponse.five_quarters_response`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/ExponentialVolterraRenewal](ExponentialVolterraRenewal.md)
