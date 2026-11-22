# C2 Cofiniteness of the Actual Leech Extension

## Abstract

The negative twisted relative C2 quotient and the full C2 quotient of the actual Leech extension are both finite dimensional over the complex numbers.

The carrier is the product of the fixed Leech lattice sector and the negative twisted parity sector. Its C2 subspace is the complex span of all minus-two products for the assembled field. Frenkel, Lepowsky, and Meurman give the classical construction. Dong, Griess, and Höhn describe a 48-axis decomposition of the moonshine module in Section 5 of arXiv:q-alg/9707008. The proof here uses the concrete modes and quotients of the Lean construction.

**Theorem 1.1 (Finite-dimensional relative quotient of the negative twisted sector).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_relative_odd_c2_cofinite`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_relative_odd_c2_cofinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Igor B. Frenkel, James Lepowsky, and Arne Meurman (1988). *Vertex Operator Algebras and the Monster*. DOI: [10.1016/S0079-8169(08)X6136-7](https://doi.org/10.1016/S0079-8169(08)X6136-7).

*Commentary.*

The relative subspace is the complex span of the minus-two products with a fixed Leech source and a negative twisted input. The finite joint generation theorem supplies highest-weight vectors in total grades 2 through 24 for the 48 signed norm-four axes. These vectors generate under strictly negative Virasoro modes. For each axis the zero mode has eigenvalue 0, 1/2, or 1/16 and every positive mode annihilates the generator.

The two odd axis modes agree by taking the twisted coordinate of the same assembled mode. Joint cyclic reduction then spans each generator's image in the quotient by representatives with a mode -2 exponent in {0, 1, 2} and a mode -1 exponent in {0, 1} per axis. The representatives over the finite generator set span the quotient. The theorem has no parameters or hypotheses.

**Theorem 1.2 (Finite-dimensional C2 quotient of the assembled extension).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_extension_c2_cofinite`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_extension_c2_cofinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Igor B. Frenkel, James Lepowsky, and Arne Meurman (1988). *Vertex Operator Algebras and the Monster*. DOI: [10.1016/S0079-8169(08)X6136-7](https://doi.org/10.1016/S0079-8169(08)X6136-7).

*Commentary.*

The fixed Leech quotient and the negative twisted relative quotient are finite dimensional. Their product maps linearly and surjectively onto the full extension quotient by sending the pair of sector classes to the class of the paired representatives. Finite dimensionality descends along that surjection. The theorem has no parameters or hypotheses.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_extension_c2_cofinite`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness.leech_relative_odd_c2_cofinite`
- Dependency: [D5/S3/VertexAlgebra/Ising/ActualLeechJointIsingGeneration](../../Ising/ActualLeechJointIsingGeneration.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2](ActualLeechJointIsingC2.md)
