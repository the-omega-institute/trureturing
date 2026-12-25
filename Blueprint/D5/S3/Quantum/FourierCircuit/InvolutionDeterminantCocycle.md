# Involution determinant cocycle

## Abstract

Complementary involution-sector transfer matrices have opposite squared determinants; the cyclic determinant identity forbids three full sector-frame pairs.

**Theorem 1.1 (Complementary sector determinant obstruction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.pair_determinant_opposite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.pair_determinant_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two three-by-three unitary matrices A and B are the two literal sector overlap transfers. Assume corresponding entry squared moduli sum to two thirds and the real part of A times the conjugate of B vanishes at each entry. The squared determinants sum to zero. The proof reuses the protected Jarlskog universal quartet and real-rephasing theorem. Both the nondegenerate and real-rephasable cases, including an exceptional zero entry, are included.

**Theorem 1.2 (No three mutually flat full involution sector frames).**

Lean statement: `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.no_three_full_involution_frames`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.no_three_full_involution_frames` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three literal unitary frames in each of the two three-dimensional sectors. Require the complementary modulus and real-part vanishing tests for every actual relative pair, as in the two-point Fourier cross-packet condition. Their squared determinants are opposite on each edge. But each sector's cyclic product of relative determinants is one, contradicting three opposite signs. The theorem concerns fully doubled sector frames, not arbitrary symmetry-free MUB quartets.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.no_three_full_involution_frames`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.pair_determinant_opposite`
- Dependency: [D5/S3/Quantum/Gauge/KobayashiMaskawaJarlskogRigidity](../Gauge/KobayashiMaskawaJarlskogRigidity.md)
