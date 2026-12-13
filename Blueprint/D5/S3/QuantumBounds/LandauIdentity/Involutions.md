# The Landau Identity for Matrix Involutions

## Abstract

The Landau square identity for finite complex matrices that square to the identity.

Let Alice and Bob each have two complex matrices on their own finite index type with decidable equality. Write S for the CHSH combination with signs plus, plus, plus, minus. Write C for minus the Kronecker product of the two local commutators. Each of the four local matrices squares to its identity.

**Theorem 1.1 (The CHSH square for arbitrary matrix involutions).**

$$S^{2}=4I+C$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the four-term square using the mixed-product rule for Kronecker products. Apply the four square-one equations. The diagonal contribution is four times the identity, and the surviving cross terms form C.

## References

- Truth anchor: `D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one`
