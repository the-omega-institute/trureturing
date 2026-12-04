# Identity-product bracelets

## Abstract

Burnside's lemma counts dihedral orbits of ordered words whose product is the identity.

**Theorem 1.1 (Number of identity-product bracelets).**

$$|(X_{n} / D_{n})| = \frac{S_{n} + R_{n}}{2n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.card_orbits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Darij Grinberg and Peter Mao (2024). *Necklaces over a group with identity product*. DOI: [10.48550/arXiv.2405.08937](https://doi.org/10.48550/arXiv.2405.08937). URL: <https://arxiv.org/abs/2405.08937>.

*Commentary.*

Let G be any finite group and let n be a positive integer. The set Xₙ consists of length-n lists in G whose product in list order is 1. The abstract dihedral group Dₙ of order 2n acts by cyclic shifts and by reversing the list while inverting every entry. In Lean, the paper's right shift is r(−1) and the reverse-and-invert generator is sr(0).

Write q for the size of G, tⱼ for the number of g in G with gʲ = 1, and dₖ for gcd(n,k). For each k from 0 through n − 1, the rotation contribution Sₙ includes the number of roots of exponent n/dₖ times q to the power dₖ − 1. A word fixed by the shift is a repeated block of length dₖ. Its ordered block product must have (n/dₖ)-th power 1. Choosing this product and the first dₖ − 1 letters uniquely determines the last letter.

For odd length n = 2m + 1, each reflection fixes qᵐ words. Choose one half freely. The other half is its reverse with inverted entries, and ordered multiplication forces the middle entry to be 1. Thus Rₙ = n qᵐ.

For positive even length n = 2m, exactly m reflections have no fixed positions and m have two. A reflection of the first kind fixes qᵐ words. For the second kind choose the intervening m − 1 entries, with ordered product u, and a first fixed entry a with a² = 1. The second fixed entry must be u⁻¹ a⁻¹ u, which also squares to 1. Each such reflection contributes t₂ times q to the power m − 1. The sum Rₙ is m times the sum of the two fixed-set sizes.

Conjugating by a rotation changes the reflection parameter by twice the rotation parameter, up to sign. This gives one reflection class for odd length and two for even length. Burnside's lemma gives exact division by 2n, including the actions at lengths one and two.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.card_orbits`
