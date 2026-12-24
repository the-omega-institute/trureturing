# A cardinality constraint for coupled transformations

## Abstract

Affine inclusion constrains the possible sizes of a finite transformation supermonoid.

**Theorem 1.1 (A supermonoid containing the coordinatewise affine maps has size one modulo three).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence.card_mod_three_of_affine_supermonoid`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence.card_mod_three_of_affine_supermonoid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the states be coordinate arrays over a four-element field. The monoid contains every coordinatewise affine map on that state space, including the constant zero transformation and uniform scaling by a nonidentity field unit.

Left composition with that scaling has cube equal to the identity. Its only fixed transformation sends every input to zero, since a nonzero coordinate cannot stay fixed under multiplication by a nonidentity field unit. The remaining transformations occur in orbits of size three.

For the eight-cell state carrier, the uncoupled family has size 2^96. The next full power of two, 2^97, is two modulo three, so it cannot be the size of a containing monoid on that carrier.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/CouplingCongruence.card_mod_three_of_affine_supermonoid`
