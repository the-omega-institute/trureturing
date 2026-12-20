# Eighth-power scalar kernel

## Abstract

The monic zonal functions H1–H4 and radial weights f1–f4 are shared by harmonic extraction and pairing. The normalized angular polynomial is a square. The correction is strictly positive for distinct positive radii and cosines between minus one and one, including reciprocal radii.

The source problem is Khandhawit Conjecture 4.3 at p = 4.

**Theorem 1.1 (distance expansion).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion` (`✓ std3`). ∎

*Citation.* Tirasan Khandhawit (2026). *Constant distance potentials, cross-polytopes and tight spherical 5-designs*. DOI: [10.48550/arXiv.2612.17520](https://doi.org/10.48550/arXiv.2612.17520). URL: <https://arxiv.org/abs/2612.17520v1>.

*Commentary.*

The monic expansion holds for every positive real dimension parameter and arbitrary real arguments.

**Theorem 1.2 (angular expansion).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angular square has constant coefficient one and four zonal coefficients b1 through b4.

**Theorem 1.3 (angular diagonal).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At cosine one the kernel equals d(d+3)/2.

**Theorem 1.4 (angular nonneg).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d at least two the angular kernel is nonnegative on the whole real line.

**Theorem 1.5 (tau ge one).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.tau_ge_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.tau_ge_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive radius the symmetrized radius is at least one.

**Theorem 1.6 (unequal radius correction pos).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.unequal_radius_correction_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.unequal_radius_correction_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction in the paired kernel is strictly positive when the radii differ, both are positive, d is at least two, and the cosine lies in the closed unit interval of absolute value.

**Theorem 1.7 (correction factor).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.correction_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.correction_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct positive radii the correction factors into the radial average minus one and the normalized correction M4.

**Theorem 1.8 (M4 pos).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.M4_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.M4_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized correction M4 is strictly positive on the full unequal-radius domain.

**Theorem 1.9 (W4 normalization).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetrized weighted row kernel equals twice the fourth power of the radius product times the angular square plus correction.

**Theorem 1.10 (W4 pos of ne).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each unequal-radius pair contributes strictly positively.

**Theorem 1.11 (W4 self).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For equal positive radii the paired kernel reduces to twice the eighth power of the radius times the angular kernel.

**Theorem 1.12 (W4 nonneg).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every pair of positive radii with a valid cosine contributes nonnegatively.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.M4_pos`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_diagonal`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_expansion`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_nonneg`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.correction_factor`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.tau_ge_one`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.unequal_radius_correction_pos`
