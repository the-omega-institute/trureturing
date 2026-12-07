# Weighted velocity tests for a shear stress

## Abstract

Two tangent derivatives select the quadratic velocity response.

**Theorem 1.1 (Two velocity derivatives of the mass, current, and stress tests).**

Lean statement: `D5/S3/Quantum/KineticMoments/TangentialVelocityTests.weighted_tests`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/KineticMoments/TangentialVelocityTests.weighted_tests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both derivations kill the common scalar weight. Their values on the velocity coordinates are scalars in the base ring. Applying the two derivations successively gives zero for the mass and current tests and a weighted symmetric product of the two directions for the stress test.

For free transport the Fourier phase depends on the projection of velocity onto the spatial wave vector. Derivatives perpendicular to that vector kill this weight. The identities supply the differentiated tests in two integrations by parts. The independent replay checks this application through exact moment integrals for compact nonnegative inputs. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1907

## References

- Truth anchor: `D5/S3/Quantum/KineticMoments/TangentialVelocityTests.weighted_tests`
