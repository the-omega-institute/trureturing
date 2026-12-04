# Uniform endpoint and tangent transfers of the Hurwitz gates

## Abstract

Uniform signed Hurwitz gates give rational endpoint and tangent transfers with a common scaled cubic.

**Theorem 1.1 (Checking a rational transfer by integer matrix entries).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.certify_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.certify_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be a finite rational square matrix. Let integer tables C and D satisfy Bᵢⱼ=Cᵢⱼ, C=Cᵀ, D=C² and DC=20D−64C entrywise. If the diagonals of C and D sum to t₁ and t₂, then B=Bᵀ, B³=20B²−64B, tr B=t₁, and tr B²=t₂. The inclusion of the integers into the rationals commutes with the finite sums and products in the matrix checks.

**Theorem 1.2 (The endpoint transfer at scale sixteen).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.endpoint_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.endpoint_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the twelve projective rays of the rational Hurwitz units. Choose each of the 64 ordered positive-real left and right rotor pairs with weight 1/64. The entry Pᵧₓ counts the gates from x to the ray y with this weight. Using the first nonzero scalar-first coordinate to choose the positive representative, the signed counts add to the endpoint count. The matrix B=16P is symmetric, satisfies B³=20B²−64B, and has first and second traces 24 and 288.

**Theorem 1.3 (The signed tangent transfer at scale thirty-two).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.tangent_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.tangent_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each ray lift x use the frame xi, xj, xk. For a gate with actual signed endpoint e, transport along the round short arc from x to e. Apply the antipodal derivative −I when the canonical lift of e is −e, then take coordinates in the destination right frame. The three-by-three block uses the same weight 1/64 for each gate. Group the terms by their signed endpoint to compute the entries. The resulting 36-coordinate matrix at scale B=32K is symmetric, satisfies B³=20B²−64B, and has first and second traces 144 and 1728. https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7404330825

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.certify_transfer`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.endpoint_certificate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzTransferKernel.tangent_certificate`
- Dependency: [D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing](TerminalTangentBearing.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](../../Quantum/AURICOmega/HurwitzGateRelation.md)
