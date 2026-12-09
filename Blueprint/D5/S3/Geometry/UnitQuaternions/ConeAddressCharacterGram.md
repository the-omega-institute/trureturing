# The character Gram and its physical adjoints

## Abstract

Two rational Gram blocks for the antipodally matched tetrahedral addresses.

**Theorem 1.1 (The rational character basis).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same four sign characters on both antipodally matched copies of the tetrahedron. Their half-weighted sign columns form an orthogonal rational basis.

**Theorem 1.2 (Pairings of all four characters).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_character_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_character_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the twelve-copy rational code Gram with entries 1, 64/729, 1/729, and 0 at Hamming distances zero through three. Distinct characters pair to zero. A matching character has the corresponding two-by-two Gram block divided by 729.

**Theorem 1.3 (Trivial and nontrivial blocks).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.twelve_copy_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.twelve_copy_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trivial block has diagonal 732 and off-diagonal 192. Each nontrivial block has diagonal 728 and off-diagonal minus 64, with the same overall factor 1/729.

**Theorem 1.4 (Adjoints on the character blocks).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_adjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_adjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If H is the unscaled two-by-two block, the pairing determines the adjoint as the inverse of H times the transpose of the operator times H. The factor 1/729 cancels. This is the Gram-adjoint part of https://github.com/the-omega-institute/trureturing-requests/issues/1536.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_adjoint`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_character_pairing`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.twelve_copy_blocks`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](ConeAddressCommutants.md)
