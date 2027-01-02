# Farkas

## Abstract

Finite affine Farkas alternatives over ordered fields.

The finite affine Farkas alternative over a linearly ordered field follows from D5.S3.Analytic.Convexity.FarkasAlternative.almost_farkas_bartl by adjoining one homogeneous coordinate.

**Theorem 1.1 (farkas).**

Lean statement: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas.farkas`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas.farkas` (`✓ std3`). ∎

*Citation.* Martin Dvorak and Vladimir Kolmogorov (2026). *Duality theory in linear optimization and its extensions -- formally verified*. DOI: [10.46298/afm.14253](https://doi.org/10.46298/afm.14253).

*Commentary.*

For finite variable and row types over a linearly ordered field, suppose every row obeys the stated affine scaling identity. Write each row as a linear part plus its value at zero, and homogenize it on the product of the variable space with the scalar field. Apply almost_farkas_bartl to the negatives of these homogeneous rows and the negative homogeneous coordinate. Nonnegative multipliers representing that coordinate give a weighted affine row sum equal to one. Otherwise the separating vector has positive homogeneous coordinate; division by it yields a variable vector at which every row is nonpositive.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas.farkas`
- Dependency: [D5/S3/Analytic/Convexity/FarkasAlternative](../../../../Analytic/Convexity/FarkasAlternative.md)
- Dependency: [D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Basic](Basic.md)
