# Depth decisions on sampled bilateral words

## Abstract

Depth decisions on sampled bilateral words.

**Theorem 1.1 (Finite endpoint laws compute success on the sampled words).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.wordSuccess_eq_classified`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.wordSuccess_eq_classified` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With equal priors for the two depths, the class probabilities give the same success as the two uniform word experiments. This applies to every decision that acts on a function of the common endpoint.

**Theorem 1.2 (Each decision contributes its exact loss).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.successProbability_mixture_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.successProbability_mixture_gap` (`✓ std3`). ∎

*Citation.* John Duchi (2023). *Lecture Notes on Statistics and Information Theory*. URL: <https://web.stanford.edu/class/stats311/lecture-notes.pdf>.

*Commentary.*

The standard finite likelihood comparison prices each incorrect decision by the lost mass. In the overlap mixture, the loss terms are the residual mass and the short mass multiplied by one minus the overlap.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.successProbability_mixture_gap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision.wordSuccess_eq_classified`
- Dependency: [D5/S3/Quantum/AURICOmega/ProjectiveDepth/EndpointObservation](EndpointObservation.md)
