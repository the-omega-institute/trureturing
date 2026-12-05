# The nine-matrix square of the two-sheet payload

## Abstract

Nine traceless rational involutions on the quaternion payload form a three-by-three square. Their products give a Jordan law and a commutant law, and dephasing in the three vertex frames follows every gate sequence and gives an exact one-step map on coefficients.

The payload coordinates are ordered 1, i, j, k, and Z = diag(1, −1), X is the swap and W = XZ. The rows of the square are I⊗Z, Z⊗I, Z⊗Z; X⊗I, I⊗X, X⊗X; X⊗Z, Z⊗X, −W⊗W. The rows correspond to the axis frame and the two half-integer frames of the 24-cell, and each row is diagonal in its own frame. The setting is Quantum Geometry, Appendix J.5.

**Theorem 1.1 (Trace pairing of the identity and the square).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.trace_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.trace_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For rational α and coefficients ζ, the matrix α I + Σ ζ_{bk} P_{bk} has trace 4α, and its product with P_{bk} has trace 4ζ_{bk}. The identity and the nine matrices are therefore linearly independent and the traces recover every coefficient.

**Theorem 1.2 (Symmetric matrices are the span of the identity and the square).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.transpose_eq_iff_eq_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.transpose_eq_iff_eq_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rational four-by-four matrix X is symmetric exactly when it equals tr(X) I/4 plus the sum of tr(X P_{bk}) P_{bk}/4. A nonsymmetric matrix differs from its expansion by its antisymmetric part.

**Theorem 1.3 (Jordan law of the square).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.comb_mul_self`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.comb_mul_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C = Σ μ_{bk} P_{bk}. Then C² is |μ|² I plus twice the combination with coefficient μ_{b,k+1} μ_{b,k+2} + ε_k μ_{b+1,k} μ_{b+2,k} at b, k, indices taken mod 3. Here ε = (1, 1, −1): each row multiplies to I and the three columns multiply to I, I and −I.

**Theorem 1.4 (Commutant of one matrix of the square).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.commute_square_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.commute_square_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix α I + Σ ζ P commutes with P_{bk} exactly when every coefficient outside row b and column k vanishes. Two matrices of the square commute when they share a row or a column and anticommute otherwise.

**Theorem 1.5 (Dephasing in a vertex frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dephasing with retention c in vertex frame a keeps the diagonal in that frame and multiplies the off-diagonal entries by c. For every rational c and every rational matrix Y, symmetric or not, it equals c Y plus 1 − c times the trace-orthogonal projection of Y onto the identity and row a of the square.

**Theorem 1.6 (Comoving frames along a gate sequence).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each native gate is a bilateral Hurwitz multiplication followed by q ↦ conj(q) i. For every finite gate sequence with product G and every vertex frame a there is a vertex frame a′ such that conjugating dephasing in frame a back through G is dephasing in frame a′, with the same frame for every rational retention and every rational matrix. The proof checks that each gate maps the three frames to the three frames up to order and signs and then inducts on the sequence.

**Theorem 1.7 (Dephasing in coefficients).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the single-sheet matrix (I + Σ ζ P)/4, dephasing in frame a keeps the three coefficients of row a and multiplies the six others by c.

**Theorem 1.8 (One beat in coefficients).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.squareNormalize_frameDephase_state`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.squareNormalize_frameDephase_state` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dephase in frame a, square and divide by the trace. With μ the dephased coefficients, the new coefficient at b, k is 2(μ_{bk} + μ_{b,k+1} μ_{b,k+2} + ε_k μ_{b+1,k} μ_{b+2,k})/(1 + |μ|²). The formula holds for every rational retention, including negative values, and every rational coefficient vector.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.comb_mul_self`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.commute_square_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_state`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.squareNormalize_frameDephase_state`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.trace_coefficients`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.transpose_eq_iff_eq_expansion`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
