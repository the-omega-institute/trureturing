# The character Gram and its physical adjoints

## Abstract

Two rational Gram blocks for the antipodally matched tetrahedral addresses.

**Theorem 1.1 (The rational character basis).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Label the even-sign tetrahedron by (u,v,u+v) in binary sign coordinates. Add the side label to all three signs for its antipode. The four half-weighted sign characters on each side form an orthogonal rational basis.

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

**Theorem 1.4 (Character blocks of the cone commutant).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_fourier_blocks_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_fourier_blocks_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each translation of the two corner bits acts by its character signs. The four characters are distinct, so commuting with every translation is equivalent to having no entries between different characters.

**Theorem 1.5 (The extending algebra is a product of four matrix algebras).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.normal_commutant_alg_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.normal_commutant_alg_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fourier conjugation preserves products. A commuting matrix is block diagonal in the four characters. Extracting the four two-by-two blocks preserves addition, multiplication and scalars, and inverse Fourier conjugation reconstructs every four-block tuple.

**Theorem 1.6 (The physical adjoint on the cone commutant).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_adjoint_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_adjoint_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The physical Gram becomes the four blocks above, with common factor 1/729. The determinants of the two unscaled block types are 498960 and 525888. For commutant operators the adjoint equation holds exactly when each corresponding block is the inverse Gram times the transposed operator block times the Gram. This gives the adjoint criterion in https://github.com/the-omega-institute/trureturing-requests/issues/1536.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.character_basis_orthogonal`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_adjoint_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.commutant_fourier_blocks_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.normal_commutant_alg_equiv`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.phase_fixed_character_pairing`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.twelve_copy_blocks`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants](ConeAddressCommutants.md)
