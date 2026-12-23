# Strict coloring polynomials of rooted orders

## Abstract

Strict coefficient tables determine the rooted order.

**Theorem 1.1 (A bounded strict-coloring polynomial determines the rooted order).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \operatorname{IsTree}\left(G\right) \Rightarrow \left(\operatorname{IsTree}\left(H\right) \Rightarrow \left(\forall r \in V,\; \forall s \in W,\; \operatorname{Proportional}\left(\operatorname{coloringPolynomial}\left(\operatorname{Ancestor}\left(G, r\right)\right), \operatorname{coloringPolynomial}\left(\operatorname{Ancestor}\left(H, s\right)\right), \operatorname{alphabetBound}\left(\operatorname{max}\left(\operatorname{card}\left(V\right), \operatorname{card}\left(W\right)\right)\right)\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{RelIso}\left(\operatorname{Ancestor}\left(G, r\right), \operatorname{Ancestor}\left(H, s\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial.rootedCompletenessAtAlphabet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assigning the new least color forces it to occur exactly once at the root. The remaining assignment splits over the child branches. Without that color the polynomial restricts to the old palette. Reconstruction matches the child branches and glues their order isomorphisms.

**Theorem 1.2 (Strict coefficient tables determine the rooted order).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \operatorname{IsTree}\left(G\right) \Rightarrow \left(\operatorname{IsTree}\left(H\right) \Rightarrow \left(\forall r \in V,\; \forall s \in W,\; \operatorname{strictRootedCoefficients}\left(G, r\right) = \operatorname{strictRootedCoefficients}\left(H, s\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{RelIso}\left(\operatorname{Ancestor}\left(G, r\right), \operatorname{Ancestor}\left(H, s\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial.rootedCompleteness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient of a monomial counts the strict colorings with that exponent profile. Equality at every palette yields equality at the sufficient palette, which gives an isomorphism of the ancestor orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial.rootedCompleteness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial.rootedCompletenessAtAlphabet`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction](FiniteAlphabetReconstruction.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients](OrientationCoefficients.md)
