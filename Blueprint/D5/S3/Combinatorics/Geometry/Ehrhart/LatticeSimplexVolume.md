# Normalized volume of a lattice simplex

## Abstract

Normalized volume of a lattice simplex

**Definition 1.1 (standardPoints).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardPoints`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardPoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use zero and the d standard unit vectors.

**Definition 1.2 (standardLatticeSimplex).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardLatticeSimplex`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardLatticeSimplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the convex hull of zero and the standard unit vectors.

**Definition 1.3 (normalizedVolume).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide real Lebesgue volume by the positive volume of the standard lattice simplex in the same dimension.

**Definition 1.4 (edgeMatrix).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.edgeMatrix`

*Formalization.* `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.edgeMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the differences from the first vertex to the other vertices as columns.

**Theorem 1.5 (normalizedVolume_simplex).**

Lean statement: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume_simplex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume_simplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized volume of the hull of d plus one integral points equals the absolute determinant of the lifted vertex matrix. Translation and linear change of variables give the absolute edge determinant, equal to the absolute lifted determinant.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.edgeMatrix`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.normalizedVolume_simplex`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardLatticeSimplex`
- Truth anchor: `D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.standardPoints`
- Dependency: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart](LatticeSimplexEhrhart.md)
