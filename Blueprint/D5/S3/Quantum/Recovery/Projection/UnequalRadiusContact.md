# Unequal-radius literal contact obstructions

## Abstract

UnequalRadiusContact

**Theorem 1.1 (Ordered adjacent contact bounds incident normalized radius).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_incident_radius_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_incident_radius_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five actual literal ordered route pairs and three negative consecutive coefficients yield the strict endpoint gain bound; reciprocal radial comparison forces the explicit incident angular-radius inequality.

**Theorem 1.2 (Two small normalized intermediate gains forbid a positive endpoint).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_small_normalized_triangle_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_small_normalized_triangle_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual ordered route product at normalized coefficients contradicts a positive endpoint when both intermediate gains are at most sqrt(t)/2. The global isolated-axis and short-arc geometry is separately proved in the written radius-cap theorem.

**Definition 1.3 (Reflected literal reciprocal-level contact chart).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.ReciprocalLevelChart`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.ReciprocalLevelChart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The endpoint and middle squared norms have product delta squared, not necessarily equal norms. Reflected planar coordinates, literal ordered routes, and angular cosine readouts encode the actual local contact.

**Theorem 1.4 (Reciprocal-level endpoint norm unique at threshold and angle).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_reciprocal_level_endpoint_norm_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_reciprocal_level_endpoint_norm_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two literal reflected reciprocal-level charts share the same scalar equation because the even and odd Gram determinants cancel via the reciprocal norm product. Strict cosine and fraction comparisons force equal intermediate offset and endpoint norm. The written angular reflection and two-block geometry supply the chart hypotheses.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.ReciprocalLevelChart`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_incident_radius_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_reciprocal_level_endpoint_norm_unique`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_small_normalized_triangle_impossible`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReciprocalPlanarAtomArity](ReciprocalPlanarAtomArity.md)
