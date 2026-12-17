# Projective coordinates and triples

## Abstract

Projective coordinates and triples

**Definition 1.1 (Affine coordinates and infinity).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a field F, the affine coordinate a corresponds to the projective point represented by (a,1). Infinity has representative (1,0). These assignments define an equivalence between the affine chart with infinity and the projective line.

**Definition 1.2 (The determinant character of a triple).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign`

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For three points on the projective line over a finite field F, take the integer-valued quadratic character of the cyclic product of the determinants of representative pairs. Rescaling the representatives multiplies that product by a nonzero square.

**Theorem 1.3 (Invariance under PSL₂).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a finite field F, every element of PSL₂(F) preserves the determinant character of each ordered projective triple. A determinant-one representative preserves each pair determinant.

**Theorem 1.4 (Transitivity on each class of distinct triples).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a finite field F, two ordered triples of pairwise distinct projective points are in the same PSL₂(F) orbit exactly when their determinant characters agree. Once the first two points are sent to infinity and zero, the third coordinates are related by determinant-one diagonal scaling exactly when their ratio is a square.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.coordinateEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_eq_iff_exists_psl`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.tripleSign_psl`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
