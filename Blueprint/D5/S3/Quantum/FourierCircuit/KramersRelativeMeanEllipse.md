# Exact actual Fourier mean ellipse and covariance separation

## Abstract

KramersRelativeMeanEllipse

**Theorem 1.1 (Actual incident covariance mode is unit).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.covMode_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.covMode_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uses both actual real coordinate mode norms from the physical Incident flatPair.

**Theorem 1.2 (Actual relative first-mode phase is unit).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.relMode_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.relMode_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uses the two actual incident first real-coordinate mode norms.

**Theorem 1.3 (Horizontal ellipse semiaxis squared).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact covariance-component formula for the first centered relative mean squared semiaxis.

**Theorem 1.4 (Vertical ellipse semiaxis squared).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact covariance-component formula for the fourth-coordinate centered relative mean squared semiaxis.

**Theorem 1.5 (Covariance ellipse directions are real-orthogonal).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two ellipse coefficients from unit covariance modes have zero real inner product, including degenerate cases.

**Theorem 1.6 (Actual centered relative mean in ellipse coordinates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.centered_relative_ellipse`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.centered_relative_ellipse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rewrites the literal centered relative mean from the previously verified actual mean-plane decomposition in terms of two covariance modes and one unit relative phase.

**Theorem 1.7 (Universal squared weighted ellipse support).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_weighted_support_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_weighted_support_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orthogonal ellipse gives the weighted real-coordinate support bound squared, including degenerate axes.

**Theorem 1.8 (Actual centered relative mean weighted support squared).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_ellipse_support_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_ellipse_support_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applies the exact generic support inequality to the actual centered relative quaternion mean.

**Theorem 1.9 (Actual intercept mean has squared norm four).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_intercept_mean_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_intercept_mean_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both physical Incident mean gates force the squared-norm-four intercept mean quaternion identity, without offset equality.

**Theorem 1.10 (Universal actual two-mean-gate weighted support).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_weighted_support`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_weighted_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Proves Theorem 2.1 of the linked source manuscript: both literal relative mean gates force the stated support inequality for every pair of nonnegative weights, without directional or offset restrictions.

**Theorem 1.11 (Horizontal squared semiaxis upper bound sixteen).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_le_sixteen`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_le_sixteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unit covariance modes give the exact upper bound on the first squared ellipse semiaxis.

**Theorem 1.12 (Vertical squared semiaxis upper bound sixteen).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_le_sixteen`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_le_sixteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unit covariance modes give the exact upper bound on the second squared ellipse semiaxis.

**Theorem 1.13 (Strict scalar semiaxis lower bound from weight ten to one).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.weighted_axis_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.weighted_axis_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact rational separation using weights ten and one, with the other squared semiaxis bounded above by sixteen.

**Theorem 1.14 (Both actual squared semiaxes are strictly above three tenths).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_axes_strict_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_axes_strict_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual simultaneous relative mean gates rule out degenerate axes and force both squared semiaxes strictly above three tenths.

**Theorem 1.15 (Actual opposite-handed covariance separation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_opposite_handed_covariance_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_opposite_handed_covariance_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Formalizes Corollary 2.2 in absolute covariance and handedness coordinates. It excludes the entire positive-width opposite-handed covariance band with squared chord distance at most three fortieths, including unequal-offset matching absolute covariances. The sqrt representation follows from the public unit covariance identity.

**Theorem 1.16 (Orthogonal phase inverse).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two nonzero orthogonal complex coefficient directions determine the entire complex phase from the two real projections.

**Theorem 1.17 (Orthogonal phase conic).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_conic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_conic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual unit phase lies on the normalized conic when expressed in nondegenerate orthogonal coefficient directions.

**Theorem 1.18 (Actual relative mean gates force exact ellipse equation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_ellipse_conic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_ellipse_conic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both actual relative mean gates guarantee nondegenerate semiaxes and the exact ellipse equation for the centered mean.

**Theorem 1.19 (Actual relative mean gates recover the comparison phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact actual relative phase follows from the two centered mean coordinates, not a free scanning parameter.

**Theorem 1.20 (Actual incident row norm harmonic).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_harmonic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_harmonic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derives the public harmonic directly from the literal row-norm field and the actual Fourier mean and mode definitions.

**Theorem 1.21 (Actual incident cubic phase constraint).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_phase_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_phase_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual incident shape and mixed mean constrain the incident first mode cubed by a division-free identity; determination requires nonzero covariance (or nonzero mixed-mean coefficient). All covariance signs and degenerate cases retained.

**Theorem 1.22 (Actual division-free relative cubic phase constraint).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two derived incident cube constraints give the division-free cubic for their actual relative phase. No relative mean assumptions are needed for this identity.

**Theorem 1.23 (Actual mean candidate and its cubic constraint).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_phase_candidate_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_phase_candidate_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual phase recovered from the two physical mean gates is the explicit signed-corner candidate; this same candidate satisfies the exact division-free relative cubic.

**Theorem 1.24 (Actual four signed mean-phase candidates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_four_phase_candidates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_four_phase_candidates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Formalizes the necessary finite phase reduction in the linked source manuscript. At fixed incident mean, intercept and covariance parameters, the literal relative phase must be one of the four signed-corner values; the same phase also satisfies the exact actual cubic. The reverse existence reconstruction and relative nonconstant mode flatness remain outside this module. No unrestricted MUB6 claim.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_axes_strict_lower`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_ellipse_support_sq`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_harmonic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_incident_phase_cube`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_intercept_mean_norm`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_four_phase_candidates`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_phase_candidate_cube`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_mean_weighted_support`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_opposite_handed_covariance_gap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_ellipse_conic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_cube`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.actual_relative_phase_inverse`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_formula`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisK_le_sixteen`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_formula`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.axisL_le_sixteen`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.centered_relative_ellipse`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.covMode_unit`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_orthogonal`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.ellipse_weighted_support_sq`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_conic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.orthogonal_phase_inverse`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.relMode_unit`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersRelativeMeanEllipse.weighted_axis_lower`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean](KramersNearMaximalMean.md)
