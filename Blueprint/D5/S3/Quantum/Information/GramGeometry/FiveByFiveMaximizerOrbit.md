# The orbit of the five-by-five maximizers

## Abstract

Real five-by-five flat-product purity maximizers form one local rotation orbit.

**Theorem 1.1 (Every two maximizing states are related by local rotations).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit.maximal_flat_purity_same_special_orthogonal_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit.maximal_flat_purity_same_special_orthogonal_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B and C be real positive semidefinite matrices on the product of two real five-dimensional spaces. Assume both give the flat quadratic readings on every real product vector and both have purity 89/625. There are two determinant-one orthogonal transformations, one for each input factor, whose Kronecker product conjugates C to B.

The equality spectrum gives an eigenvalue-five anchor for each raw Gram. Their resulting four-forms have normals of the same length. A local rotation matches the normals and hence the four-form pairings. The pairing identity extends to the full matrices by product basis vectors. In odd dimension the sign of one factor can be changed without changing conjugation, so both factors can have determinant one.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/FiveByFiveMaximizerOrbit.maximal_flat_purity_same_special_orthogonal_orbit`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram](AnchoredFiveByFiveGram.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity](FiveByFiveFlatProductPurity.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FourPlaneNormComposition](FourPlaneNormComposition.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLeadingSpectrum](RealFiveByFiveLeadingSpectrum.md)
