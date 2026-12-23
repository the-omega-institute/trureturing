# Calibration across observation times

## Abstract

The exact gain set for bounded errors and a common drift of bounded slope.

**Theorem 1.1 (Pairwise consistency under a Lipschitz drift bound).**

Lean statement: `D5/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a finite nonempty family of real sample times, subtract the gain-scaled template from every reading. A single drift and individually bounded errors explain these residuals exactly when every pairwise residual difference is bounded by the two error tolerances plus the drift rate times the absolute time difference.

The maximum of the downward cones from the lower residual endpoints is a global Lipschitz drift. Each cone controls its own lower endpoint and the pairwise inequalities control every upper endpoint. Repeated times share a drift value and add no drift allowance. The interval selection principle appears in Proposition 2.9 of https://arxiv.org/abs/2306.14042.

The compact retarded source provides early and late zero-response windows around a nonzero tide. The deterministic test applies to reduced four-cell readings with a common drift on the actual acquisition clock and independently justified tolerances.

Retarded and rational replay https://github.com/the-omega-institute/trureturing-experiments/blob/eefec2f106d5b13c7d9a0c33290b8368fd7041df/experiments/quantum-geometry/compact-ward-density/README.md

## References

- Truth anchor: `D5/S3/ConceptDynamics/Experiment/LipschitzDriftCalibration.feasible_iff`
