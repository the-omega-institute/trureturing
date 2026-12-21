# Harmonic extraction

## Abstract

Homogeneous zonal polynomials of degrees one through four are harmonic for unit directions. Separating odd and even restrictions, homogenizing and applying the polynomial Laplacian extracts the four weighted identities from an eighth-power distance potential.

The source problem is Khandhawit Conjecture 4.3 at p = 4.

**Theorem 1.1 (separate).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.separate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.separate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Homogeneous harmonic polynomials of degrees one through four and a constant that sum to zero on the unit sphere vanish individually in positive dimension.

**Theorem 1.2 (unit zonal rows).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.unit_zonal_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.unit_zonal_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Constancy of the eighth-power potential on the unit sphere forces the four weighted zonal equations. Zero radii contribute zero to every positive-degree term.

**Theorem 1.3 (sphere zonal rows).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.sphere_zonal_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.sphere_zonal_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation and positive scaling of the original testing sphere preserve the weighted zonal equations with radii divided by its radius.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.separate`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.sphere_zonal_rows`
- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.unit_zonal_rows`
- Dependency: [D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing](Pairing.md)
