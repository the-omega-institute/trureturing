# Common signed matching of two Born null lines

## Abstract

Common signed matching of two Born null lines

**Theorem 1.1 (Orthogonal matched Born null lines force the same signed matching).**

Lean statement: `D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.actual_born_common_signed_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.actual_born_common_signed_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two rank-three real Bloch Gram sectors from normalized complex spinors. Equal matched diagonal adjugate entries and strict paired bounds force both signed-minor axes to have nonzero entries at all four sites. Orthogonality then equates their products of within-pair signs. A common signed double transposition preserves both lines and each line has its own eigenvalue.

As a consequence of the displayed matching and the adjugate identity, each invariant line for a signed double transposition has equal squared coordinates within each mate pair. The adjugate identity then gives the two cofactor equalities. The cofactor equalities remain explicit assumptions for the forward physical statement.

If the two orthogonal lines have the same eigenvalue, they span its two-dimensional eigenspace. The matching is a self-adjoint involution with the two opposite eigenvalues of multiplicity two. Any axis orthogonal to both lines therefore belongs to the opposite eigenspace.

Under a common site-sign change, existence of a common matching is preserved. Its relative sign is multiplied by the product of the four site signs.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.actual_born_common_signed_matching`
- Dependency: [D5/S3/Quantum/FourierCircuit/ActualBornAdjugate](ActualBornAdjugate.md)
