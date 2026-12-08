# Two sectors of an octant-invariant density

## Abstract

Simultaneous permutations of the four vertex labels act on both labeled sheets.

**Theorem 1.1 (Unique constant and orthogonal sectors).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.sectors_recover`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.sectors_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every invariant real eight-by-eight matrix is uniquely determined by its two two-by-two matrices. The first acts in the constant direction of the vertex labels. The second acts on the three-dimensional orthogonal complement.

**Theorem 1.2 (Positivity of the two sectors).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.combined_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.combined_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The eight-slot matrix is positive semidefinite exactly when both two-by-two sectors are positive semidefinite. An orthogonal Walsh matrix separates the constant direction from the three orthogonal directions.

**Theorem 1.3 (Retention in the physical basis).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.retain_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.retain_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Retention keeps each diagonal entry and multiplies each off-diagonal entry by the supplied retention factor.

**Theorem 1.4 (Normalized square in the two sectors).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_sector_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_sector_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both sectors are dephased toward the same matrix of physical occupations. Their squares act separately and are divided by the sum of the constant-sector square trace and three times the orthogonal-sector square trace.

**Theorem 1.5 (The normalized square is a density precisely for a nonzero retained matrix).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_beat_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_beat_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an invariant real symmetric input, the normalized square is invariant, positive semidefinite and of trace one exactly when the retained matrix is nonzero.

**Theorem 1.6 (Classes of ordered addresses).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_orbits`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two ordered addresses are related by a simultaneous vertex permutation exactly when they agree on both ordered sheet labels and on whether the two vertex labels match.

**Theorem 1.7 (Eight address classes).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.all_eight_address_classes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.all_eight_address_classes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the four ordered pairs of sheets has a class with equal vertex labels and a class with distinct vertex labels. Both classes occur.

**Theorem 1.8 (The probability of an individual address).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_probabilities`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_probabilities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An address has probability given by the square of its retained entry divided by the square trace. For equal vertex labels the entry is one fourth of the constant-sector entry plus three fourths of the orthogonal-sector entry. For distinct labels it is one fourth of their difference.

**Theorem 1.9 (Total address probability).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.address_probabilities_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.address_probabilities_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real symmetric frame, the sum over all ordered addresses is one exactly when the retained matrix is nonzero. The square trace is the sum of squared retained entries.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.address_probabilities_sum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.all_eight_address_classes`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.combined_posSemidef`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_beat_density`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_sector_recurrence`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_orbits`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_probabilities`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.retain_entries`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.sectors_recover`
