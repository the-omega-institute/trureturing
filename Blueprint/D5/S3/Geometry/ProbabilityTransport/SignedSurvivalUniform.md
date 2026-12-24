# Uniform survival correction with a signed residual

## Abstract

The upper cutoff remains optimal for uniform error with a signed survival residual.

**Theorem 1.1 (An upper cutoff attains every feasible uniform tolerance).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform.exists_signed_uniform_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform.exists_signed_uniform_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the finite correcting measure P be carried by (0,c] and let the signed residual have an integrable density on a measure carried by [c,∞), with c positive. The signed total mass d lies between zero and the density cap times P's mass. Each correcting density is measurable, lies between zero and the cap, and has total mass d.

Apply the one-sided cutoff theorem to mass d concentrated at c. This yields one cutoff profile that maximizes the correcting survival integral at every nonnegative threshold. Its read on [0,c] is at most d times 1 − t/c. The actual residual is affine there, so subtracting the cutoff correction leaves an error at least t/c times the residual at c.

A feasible competitor at tolerance ε bounds the residual at c and throughout the tail, where all corrections vanish. Below c the affine lower bound controls the negative error and maximality of the correcting read controls the positive error. The same cutoff works at every tolerance attained by any competitor. Pointwise absolute optimality can fail for signed residuals.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/SignedSurvivalUniform.exists_signed_uniform_cutoff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/OneSidedSurvivalCorrection](OneSidedSurvivalCorrection.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/SeparatedSurvivalResidual](SeparatedSurvivalResidual.md)
