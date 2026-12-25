# Exact incidence recovery cone and Schmidt reduction

## Abstract

Exact incidence recovery cone and Schmidt reduction

**Theorem 1.1 (Exact row affine residual).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_affine_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_affine_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two diagonal residual terms equal the affine interpolation between the stated endpoint coefficients.

**Theorem 1.2 (Exact arbitrary two-coordinate determinant).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_determinant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete row determinant equals the previously established four-endpoint scalar residual, for arbitrary real row coefficients.

**Theorem 1.3 (Closed rotated cone equivalence).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_minors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_minors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative risk and offdiagonal coefficients, the finite rotated cone is equivalent to every two-coordinate scalar principal-minor test on the full probability interval, including zero risk.

**Theorem 1.4 (Exact two-coordinate resolvent cone).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_resolvent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_resolvent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With strictly positive risk and nonnegative row coefficients, every probability resolvent inequality holds precisely when the finite rotated cone is feasible.

**Theorem 1.5 (Unit product vectors and probability simplex).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_unit_iff_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_unit_iff_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative unit product-vector quartic positivity is equivalent to every probability simplex row inequality.

**Theorem 1.6 (Absolute magnitude reduction).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_abs_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_abs_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing real coordinates by absolute magnitudes can only decrease the quartic residual; the same squares remain in every diagonal contribution.

**Theorem 1.7 (Exact quartic homogeneity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling either real product-vector factor scales the whole quartic by the indicated product of squared scalars.

**Theorem 1.8 (All real product-vector quartic equivalence).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_all_iff_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_all_iff_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unrestricted real product-vector quartic positivity condition is exactly equivalent to the row probability simplex inequalities, including zero vectors.

**Theorem 1.9 (Concrete rational three-column route certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_cones`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_cones` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The indicated two nontrivial row cones, singleton conditions, three source allocation sums and strict improvement over the canonical radical benchmark all hold with exact rational witnesses.

**Theorem 1.10 (All probability resolvents on the improving three-column decoder).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_resolvents`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_resolvents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both nontrivial concrete row resolvents hold for every probability in the unit interval at the stated risk strictly below the canonical benchmark.

**Theorem 1.11 (Exact Schmidt tangent remainder).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_tangent_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_tangent_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar Schmidt resolvent term differs from its tangent by the displayed nonnegative rational remainder, under positive risk and nonnegative inputs.

**Theorem 1.12 (Uniform Schmidt upper bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every length-r Schmidt probability list has a scalar resolvent sum bounded by the uniform-spectrum value at positive risk.

**Theorem 1.13 (Weighted integer-branch coefficient equivalence).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same-label coefficient is exactly the squared source coordinate, and a cross-label coefficient is bounded by it precisely when the weighted local Perron comparison holds.

**Theorem 1.14 (Weighted cross-branch strict gain criterion).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_gain_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_gain_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A cross-label gain is strictly positive exactly when the local weighted comparison fails, for positive source coordinate, destination multiplicity and reference dimension.

**Theorem 1.15 (Uniform Schmidt attainment).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constant padded Schmidt list normalizes exactly and reaches the uniform upper bound, including zero self-route coefficient.

**Theorem 1.16 (Exact row Schmidt elimination).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_schmidt_elimination`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_schmidt_elimination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite row with heterogeneous positive multiplicity and rank, all supported Schmidt-spectrum resolvent inequalities are equivalent to a single uniform-spectrum reduced row inequality.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_abs_le`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_all_iff_probability`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_scale`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.quartic_unit_iff_probability`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_affine_residual`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_minors`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_cone_iff_resolvent`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_determinant`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.row_schmidt_elimination`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_tangent_identity`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_attains`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.schmidt_uniform_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_cones`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.three_column_improving_resolvents`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_coefficient`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/IncidenceRecoveryCone.weighted_branch_gain_iff`
- Dependency: [D5/S3/Quantum/Recovery/Projection/NestedStarReferenceOptimum](NestedStarReferenceOptimum.md)
