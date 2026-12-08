# Energy and inertia of a rotating line

## Abstract

Radial momentum balance and the dominant energy inequality constrain the excess energy and inertia of a rotating line.

**Theorem 1.1 (Exact excess relation and the minimum profile).**

Lean statement: `D5/S3/Geometry/Lorentz/RotatingStringEnergy.excess_identity_and_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/RotatingStringEnergy.excess_identity_and_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The domain is the normalized half segment from zero to one. The squared endpoint speed lies in the half-open interval from zero to one. The energy profile is continuous and everywhere at least the tension. The tension satisfies the stated radial momentum equation and has prescribed endpoint value mu.

The tension and energy profiles are everywhere at least mu. The excess energy and radial second moment are nonnegative. The energy excess minus twice the squared endpoint speed times the inertia excess equals the integral of the positive square-root weight times the local energy minus tension.

Equality in that excess relation holds precisely when both profiles equal mu throughout the segment. The proof uses the sign of the tension derivative and integration by parts, followed by the positivity of the weight and continuity of the profiles.

The physical application is to symmetric rotating strings at fixed endpoint motion and prescribed endpoint tension. The unit-speed limit is excluded. The constant Nambu–Goto profile attains the minimum in the stated equilibrium class. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2108

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/RotatingStringEnergy.excess_identity_and_minimum`
