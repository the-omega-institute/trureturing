# Projective coordinates and triples

## Abstract

Projective coordinates and triples

**Definition 1.1 (Affine coordinates and infinity).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The point with affine coordinate a has representative (a,1). The extra point has representative (1,0). In these coordinates the upper transvection adds its parameter and fixes infinity.

**Theorem 1.2 (The determinant character of a triple).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rescaling the three representatives multiplies the product of cyclic determinants by a square, so the quadratic character descends to projective points.

**Theorem 1.3 (Invariance under PSL₂).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Determinant-one transformations preserve every pair determinant and thus preserve the projective triple character.

**Theorem 1.4 (Transitivity on each class of distinct triples).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two ordered triples of pairwise distinct projective points are in the same PSL₂ orbit exactly when their determinant characters agree. Normalize the first two points to infinity and zero. The two third coordinates differ by a square precisely when the diagonal determinant-one action can identify them.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
