# Same-tolerance transport with a prescribed survival residual

## Abstract

Uniform survival slack bounds the loss incurred by restoring the original tolerance.

**Theorem 1.1 (Stability at the original tolerance under uniform slack).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual.same_tolerance_of_slack`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual.same_tolerance_of_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P and Q be finite measures supported on positive times and let a coupling join them. Let F and G be integrable readouts on the respective marginals. Fix a common residual R, a nonnegative cap, zero signed mass, separate part budgets, and an error tolerance ε. Admissible profiles satisfy |R(t) + correction(t)| ≤ ε for each t ≥ 0. Their objective is the integral of the absolute signed tail in the readout coordinate.

Assume each marginal admits a profile at tolerance ε − δ for one δ > 0. Let C and D be the coupling costs for survival and readout, each multiplied by the cap. Let M be the cap times the sum of the two first absolute readout moments. The two supremal objectives at tolerance ε differ by at most δD/(δ + C) + CM/(δ + C).

Transport a profile at tolerance ε and mix the transported profile with one on the target margin at tolerance ε − δ. The weights δ/(δ + C) and C/(δ + C) give the original tolerance by the triangle inequality. The affine constraint retains the same residual because the weights add to one. The cap, signed mass and part budgets are preserved by convexity.`D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout`

The reverse triangle inequality for the integrated absolute tail bounds the readout loss of this mixture. The first absolute moments bound the contribution of the anchor and the untransported fraction of the source objective. Taking suprema and exchanging the two marginals gives the absolute bound. The margin assumption is a condition on the prescribed residual and the two feasible sets.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/PrescribedSurvivalResidual.same_tolerance_of_slack`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout](JointSurvivalReadout.md)
- Narrative reference: [D5/S3/Geometry/ProbabilityTransport/JointSurvivalReadout](JointSurvivalReadout.md)
