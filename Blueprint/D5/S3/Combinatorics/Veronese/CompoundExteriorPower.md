# Ordered minors and exterior powers

## Abstract

The characteristic polynomial of a matrix of ordered minors equals that of its exterior power.

**Theorem 1.1 (Characteristic polynomial in exterior-power coordinates).**

$$\operatorname{charpoly}\left(\operatorname{Compound}\left(A, k\right)\right)=\operatorname{charpoly}\left(\operatorname{ExteriorPower}\left(A, k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/CompoundExteriorPower.compound_charpoly_eq_exteriorPower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real square matrix A on Fin n and any natural k, each ordered k-tuple corresponds to its underlying k-element subset. The dual coordinate of the exterior power on the images of the selected basis vectors evaluates to the determinant of the corresponding submatrix. Transposition in the dual-coordinate formula preserves the determinant. Reindexing leaves the characteristic polynomial unchanged.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/CompoundExteriorPower.compound_charpoly_eq_exteriorPower`
- Dependency: [D5/S3/Combinatorics/Veronese/PrincipalMinors](PrincipalMinors.md)
