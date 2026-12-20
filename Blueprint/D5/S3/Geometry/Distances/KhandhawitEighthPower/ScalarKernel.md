# Eighth-power scalar kernel

## Abstract

The monic zonal functions H1–H4 and radial weights f1–f4 are shared by harmonic extraction and pairing. The normalized angular polynomial is a square. The correction is strictly positive for distinct positive radii and cosines between minus one and one, including reciprocal radii.

The source problem is Khandhawit Conjecture 4.3 at p = 4.

**Theorem 1.1 (distance expansion).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion` (`✓ std3`). ∎

*Citation.* Tirasan Khandhawit (2026). *Constant distance potentials, cross-polytopes and tight spherical 5-designs*. DOI: [10.48550/arXiv.2612.17520](https://doi.org/10.48550/arXiv.2612.17520). URL: <https://arxiv.org/abs/2612.17520v1>.

*Commentary.*

Sections 1.1–1.2 supply the monic basis and general expansion. The explicit degree-four coefficients give the repository specialization for every positive real dimension parameter and arbitrary real arguments.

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

The correction in equation (5) equals twice the sum of the radial gap and the three weighted harmonic gaps. The gap comparisons and scalar discriminant estimate give strict positivity when the symmetrized radii differ. When the symmetrized radii agree but the original radii differ, the harmonic gaps vanish and the radial gap is strictly positive. Both arguments cover positive radii, d at least two, and cosines in [-1, 1]. For distinct positive radii, dividing the correction by the positive radial average minus one gives the normalized expression in equation (6).

**Theorem 1.7 (W4 normalization).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetrized weighted row kernel equals twice the fourth power of the radius product times the angular square plus correction.

**Theorem 1.8 (W4 pos of ne).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each unequal-radius pair contributes strictly positively by W4_normalization, angular_nonneg and unequal_radius_correction_pos. The positive radial prefactor multiplies the sum of a nonnegative angular kernel and a strictly positive correction.

**Theorem 1.9 (W4 self).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For equal positive radii the paired kernel reduces to twice the eighth power of the radius times the angular kernel.

**Theorem 1.10 (W4 nonneg).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every pair of positive radii with a valid cosine contributes nonnegatively.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_nonneg`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_normalization`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_pos_of_ne`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.W4_self`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_diagonal`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_expansion`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.angular_nonneg`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.distance_expansion`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.tau_ge_one`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/ScalarKernel.unequal_radius_correction_pos`
