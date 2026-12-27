# Actual Fourier mean-plane obstruction in the radius-three-eighth disk

## Abstract

KramersNearMaximalMean

**Theorem 1.1 (Normalized three-row mean product).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.mean_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.mean_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic real Parseval gives the mean product exactly from the existing mean and mode definitions.

**Theorem 1.2 (Literal relative real mean).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_re`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_re` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expands the actual relative quaternion multiplication and applies literal mean-product Parseval.

**Theorem 1.3 (Literal relative fourth quaternion-coordinate mean).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imK`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imK` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expands the fourth actual relative quaternion component and applies centered cross-profile Parseval.

**Theorem 1.4 (Literal relative second quaternion-coordinate mean).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imI`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imI` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Computes the actual second relative component mean from the two physical incident intercepts and means.

**Theorem 1.5 (Literal relative third quaternion-coordinate mean).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imJ`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imJ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Computes the actual third relative component mean from the two physical incident intercepts and means.

**Theorem 1.6 (Centered mixed-coordinate circular polarization identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both polarizations appear with opposite conjugation, giving the literal centered mixed-coordinate mean.

**Theorem 1.7 (Positive circular-polarization magnitude).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_plus`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_plus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact complex norm-square expansion retains the signed imaginary covariance term.

**Theorem 1.8 (Negative circular-polarization magnitude).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_minus`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_minus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complementary complex norm-square expansion retains the opposite sign.

**Theorem 1.9 (Scalar corner and handed-annulus separation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.corner_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.corner_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The certified same-handed annulus or opposite-handed disk is incompatible with the corner distance inequalities; its scalar hypotheses are supplied jointly in the actual mean-disk obstruction below.

**Theorem 1.10 (Absolute covariance cutoff for the radius-three-eighth mean disk).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.covariance_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.covariance_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The certified rational bound C<5/11 follows from C squared bounded by the radius-three-eighth mean-square times one plus C.

**Theorem 1.11 (Handedness cutoff for unit centered modes).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.handedness_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.handedness_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit covariance/handedness identity and C<5/11 imply strict handedness greater than eight ninths in magnitude after sign normalization.

**Theorem 1.12 (Actual incident constant-mode mean gates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_gates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_gates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both incident physical intercept square identities are derived from actual flatPair mean gates.

**Theorem 1.13 (Actual incident nonconstant-mode magnitude gates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mode_gates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mode_gates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both centered real-coordinate mode norm squares are forced by the actual incident flatPair hypotheses.

**Theorem 1.14 (Actual mean disk forces strict covariance bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_covariance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_covariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual library mean-covariance identity and the closed disk of means force absolute covariance strictly below five elevenths.

**Theorem 1.15 (Actual mean disk forces strict nonzero handedness).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_handedness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_handedness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual incident flatness and radius-three-eighth mean disk force handedness magnitude strictly above eight ninths; neither sign branch is discarded.

**Theorem 1.16 (Actual relative mean-plane circular-polarization decomposition).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_relative_mean_plane`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_relative_mean_plane` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combines both actual relative mean identities into the exact complex AF mean, as an intercept product, a mean product, and a sum of centered circular polarizations. This decomposition is consumed by the actual full disk exclusion.

**Theorem 1.17 (Opposite circular-polarization cross-sum bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.cross_polarization_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.cross_polarization_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact scalar half-angle comparison bounds the normalized opposite-polarization overlap by twenty elevenths.

**Theorem 1.18 (Actual circular polarization norm and covariance equations).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_polarization_magnitudes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_polarization_magnitudes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual physical incident modes have complementary polarization squares summing to four and product twice the absolute covariance.

**Theorem 1.19 (Actual centered relative mean annulus or disk).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_centered_relative_dichotomy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_centered_relative_dichotomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All actual radius-three-eighth incident mean profiles fall in the same-handed annulus of inner radius 32/9 and outer radius 4, or the opposite-handed disk of radius 20/11. Both sign cases are proved, not assumed.

**Theorem 1.20 (Actual relative mean intercept lies near its signed axis point).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_intercept_axis_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_intercept_axis_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed mean disk gives a relative intercept perturbation strictly smaller than 9/25 from the actual signed-axis reference, with no directional restriction.

**Theorem 1.21 (Actual relative mean gates imply a signed target corner perturbation).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two actual mean gates bound the signed corner deviation by 45/184, using the exact two remaining components and actual incident mean bounds.

**Theorem 1.22 (Signed physical target corner and intercept axis are separated).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All signed axis and corner cases have distance strictly above 49/20, either below 5/2 or above 5.

**Theorem 1.23 (Full actual radius-three-eighth mean-plane exclusion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the literal protected Incident model, both mean squares at most 9/64 imply that the two relative mean gates cannot hold together. This exactly formalizes the mean-plane obstruction of MUB_NEAR_MAXIMAL_MEAN_PLANE.md Theorem 1.1, not unrestricted dimension-six MUB existence.

**Theorem 1.24 (Simultaneous actual relative Fourier flatness is impossible in the near-maximal disk).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_not_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_not_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The native mean-plane obstruction excludes simultaneous normalized relative flatPair mass six for the two physical components, with arbitrary incident mean directions and unequal offsets permitted. The earlier physical frame normalization is a separate attachment and no general MUB6 conclusion is claimed.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_centered_relative_dichotomy`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_distance`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_corner_error`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_covariance`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_disk_handedness`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_intercept_axis_error`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_not_flat`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_disk_obstruction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mean_gates`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_mode_gates`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_polarization_magnitudes`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.actual_relative_mean_plane`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.corner_separation`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.covariance_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.cross_polarization_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.handedness_bound`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.mean_product`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_identity`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_minus`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.polarization_plus`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imI`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imJ`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_imK`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersNearMaximalMean.relative_mean_re`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersAffineYObstruction](KramersAffineYObstruction.md)
