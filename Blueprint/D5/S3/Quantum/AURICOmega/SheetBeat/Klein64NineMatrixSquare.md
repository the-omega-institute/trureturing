# The nine-matrix square of the two-sheet payload

## Abstract

Nine explicit rational matrices on the quaternion payload form a three-by-three square. The expansion of any rational matrix in the identity and the square is its symmetric part, and dephasing in the three vertex frames follows every gate sequence to one frame; for each retention other than 1, a single matrix diagonal in that frame already singles it out.

The payload coordinates are ordered 1, i, j, k, and Z = diag(1, −1), X is the swap and W = XZ. The rows of the square are I⊗Z, Z⊗I, Z⊗Z; X⊗I, I⊗X, X⊗X; X⊗Z, Z⊗X, −W⊗W. The rows correspond to the axis frame and the two half-integer frames of the 24-cell. The nine matrices are symmetric involutions with trace zero, and each row is diagonal in its own frame; these properties of the explicit matrices are not stated as theorems here. All matrices, coefficients and retentions are rational. The setting is Quantum Geometry, Appendix J.5.

**Theorem 1.1 (The expansion in the identity and the square is the symmetric part).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.expansion_eq_symm_part`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.expansion_eq_symm_part` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational four-by-four matrix X, tr(X) I/4 plus the sum of tr(X P_{bk}) P_{bk}/4 equals (X + Xᵀ)/2. As a consequence, X is symmetric exactly when it equals this expansion, and a nonsymmetric matrix differs from its expansion by its antisymmetric part (X − Xᵀ)/2.

**Theorem 1.2 (Dephasing in a vertex frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dephasing with retention c in vertex frame a keeps the diagonal in that frame and multiplies the off-diagonal entries by c. For every rational c and every rational matrix Y, symmetric or not, it equals c Y plus 1 − c times the projection tr(Y) I/4 + Σ_k tr(Y P_{ak}) P_{ak}/4 of Y onto the identity and row a of the square.

**Theorem 1.3 (Comoving frames along a gate sequence).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each native gate is a bilateral Hurwitz multiplication followed by q ↦ conj(q) i. For every finite gate sequence with product G and every vertex frame a there is a vertex frame a′ such that conjugating dephasing in frame a back through G is dephasing in frame a′, for every rational retention and every rational matrix. For each single rational retention c ≠ 1, one test matrix already identifies a′: every vertex frame a″ for which the conjugated dephasing with retention c agrees with dephasing in a″ at the single matrix P_{a′0}, which is diagonal in frame a′, is a′. The form with every rational matrix follows. At c = 1 dephasing is the identity and every frame has the property. Existence follows because each gate maps the three frames to the three frames up to order and signs, by induction on the sequence. For uniqueness, the expansion of the dephasing with c ≠ 1 gives equal projections of P_{a′0} onto the two frames, hence equal dephasing at retention 0; dephasing in frame a′ keeps P_{a′0}, while dephasing in any other frame sends it to 0.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.expansion_eq_symm_part`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.frameDephase_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare.gateProduct_conj_frameDephase`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
