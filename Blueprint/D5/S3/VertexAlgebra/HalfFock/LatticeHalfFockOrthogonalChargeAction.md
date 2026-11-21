# Charge transport on orthogonal oscillators

## Abstract

The native charge-pair action on one oscillator and the actual twisted ground.

**Theorem 1.1 (The charge pair acts on the ground of an orthogonal oscillator).**

Lean statement: `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.correctedField_charge_pair_orthogonal_one_oscillator`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.correctedField_charge_pair_orthogonal_one_oscillator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bojko Bakalov and Victor G. Kac (2004). *Twisted Modules over Lattice Vertex Algebras*. DOI: [10.1142/9789812702562_0001](https://doi.org/10.1142/9789812702562_0001). URL: <https://arxiv.org/abs/math/0402315v1>.

*Commentary.*

Let D be a lattice datum with unit Gram determinant, and let charge be any lattice charge. At any oscillator frequency j, form the linear combination P of the variables X(i,j) with complex coefficients c(i). Suppose the sum of c(i) times the Gram pairing of charge with the i-th unit charge is zero. For every actual ground vector g, the raw coefficient at exponent -chargeNorm D charge of the corrected field of the sum of the two vacuum sources at charge and -charge sends P tensor g to P tensor groundAction D hu charge g scaled by 2 * chargeScalar D charge.

The single-variable coefficient identity makes the correction term linear in the Gram pairing. Summing over colors kills that term and leaves multiplication by P applied to the vacuum coefficient. At the specified exponent the creation coefficient is one. The opposite charge has the same norm, scalar, and ground action, so the two terms add. The sum counts both source terms also at zero charge.

**Theorem 1.2 (Fixed-mode stability gives ground transport on an orthogonal oscillator).**

Lean statement: `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.groundAction_mem_of_fixedParitySlice_stable`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.groundAction_mem_of_fixedParitySlice_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bojko Bakalov and Victor G. Kac (2004). *Twisted Modules over Lattice Vertex Algebras*. DOI: [10.1142/9789812702562_0001](https://doi.org/10.1142/9789812702562_0001). URL: <https://arxiv.org/abs/math/0402315v1>.

*Commentary.*

Let S be a complex submodule of the actual negative-parity space stable under all fixed-source integer modes. With D, hu, charge, j, c, and the orthogonal P as above, suppose x belongs to S and has underlying tensor P tensor g. Then P tensor groundAction D hu charge g belongs to the image of S under the inclusion into the actual tensor module.

The involution exchanges the vacuum sources at opposite charges, so their sum is fixed. The charge norm is even, and the integer mode chargeNorm D charge / 2 - 1 has raw exponent -chargeNorm D charge. Apply that fixed mode to x and divide by the nonzero coefficient scalar.

## References

- Truth anchor: `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.correctedField_charge_pair_orthogonal_one_oscillator`
- Truth anchor: `D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.groundAction_mem_of_fixedParitySlice_stable`
- Dependency: [D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockParityField](LatticeHalfFockParityField.md)
