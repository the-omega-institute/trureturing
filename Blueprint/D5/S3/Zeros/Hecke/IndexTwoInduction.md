# Two cosets and the full local polynomial

## Abstract

Actual index-two induction has a two-coset polynomial formula with its unrestricted square parameter.

Let k be any commutative ring, G any group, H a subgroup of index two, c an element outside H and chi:H->k^units a character. The group may be infinite. The index implies c^2 belongs to H; put delta=chi(c^2). This unit need not equal its inverse. There is no assumption on the characteristic or semisimplicity.

**Definition 1.1 (The scalar character representation).**

$$\forall k \in \operatorname{CommSemiring}\left(\right), G \in \operatorname{Group}\left(\right), H \in \operatorname{Subgroup}\left(G\right), chi \in \operatorname{Hom}\left(H, \operatorname{Units}\left(k\right)\right), h \in H, x \in k,\; \operatorname{apply}\left(\operatorname{scalarCharacter}\left(chi\right), h, x\right) = \operatorname{mul}\left(\operatorname{chi}\left(h\right), x\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/IndexTwoInduction.scalarCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar H-action on k sends x to chi(h)*x. Multiplicativity of chi gives the representation laws.

**Definition 1.2 (Two evaluations reconstruct a covariant function).**

$$\forall k \in \operatorname{CommSemiring}\left(\right), G \in \operatorname{Group}\left(\right), H \in \operatorname{Subgroup}\left(G\right), c \in G, chi \in \operatorname{Hom}\left(H, \operatorname{Units}\left(k\right)\right), f \in \operatorname{Coind}\left(H, chi\right),\; \left(\operatorname{index}\left(H\right) = 2 \land \operatorname{notMem}\left(c, H\right)\right) \Rightarrow \operatorname{coindCoordinates}\left(H, c, chi, f\right) = \operatorname{pair}\left(\operatorname{apply}\left(f, 1\right), \operatorname{apply}\left(f, c\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/IndexTwoInduction.coindCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coinduced module consists of functions f:G->k satisfying f(h*g)=chi(h)*f(g). Evaluation f -> (f(1),f(c)) is a linear equivalence. Its inverse sends (u,v) to chi(g)*u for g in H and to chi(g*c^-1)*v otherwise. The scalar action and this coinduced equivalence already hold over a commutative semiring. In the second case g*c^-1 belongs to H. Multiplying g on the left by an element of H preserves the branch and proves covariance. Covariance also proves the reconstruction identity for every g.

**Definition 1.3 (Coordinates on actual induction).**

$$\forall k \in \operatorname{CommRing}\left(\right), G \in \operatorname{Group}\left(\right), H \in \operatorname{Subgroup}\left(G\right), c \in G, chi \in \operatorname{Hom}\left(H, \operatorname{Units}\left(k\right)\right), f \in \operatorname{Ind}\left(H, chi\right),\; \left(\operatorname{index}\left(H\right) = 2 \land \operatorname{notMem}\left(c, H\right)\right) \Rightarrow \operatorname{inducedCoordinates}\left(H, c, chi, f\right) = \operatorname{pair}\left(\operatorname{apply}\left(\operatorname{indCoindIso}\left(chi, f\right), 1\right), \operatorname{apply}\left(\operatorname{indCoindIso}\left(chi, f\right), c\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/IndexTwoInduction.inducedCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the canonical finite-index induction/coinduction equivalence with the two evaluations. This identifies Mathlib's actual IndV quotient with k^2. In its convention, [h*g,chi(h)*x]=[g,x] and r.[g,x]=[g*r^-1,x]. No averaging or division by the index occurs. In particular the induced module is finite free with a basis indexed by Fin 2; its rank is two when k is nonzero.

**Theorem 1.4 (The full coset polynomial retains chi(c squared)).**

$$\forall k \in \operatorname{CommRing}\left(\right), G \in \operatorname{Group}\left(\right), H \in \operatorname{Subgroup}\left(G\right), c \in G, chi \in \operatorname{Hom}\left(H, \operatorname{Units}\left(k\right)\right),\; \left(\operatorname{index}\left(H\right) = 2 \land \operatorname{notMem}\left(c, H\right)\right) \Rightarrow \operatorname{charpoly}\left(\operatorname{IndAction}\left(chi, c\right)\right) = \operatorname{sub}\left(\operatorname{pow}\left(\operatorname{X}\left(\right), 2\right), \operatorname{C}\left(\operatorname{chi}\left(\operatorname{pow}\left(c, 2\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/IndexTwoInduction.induced_coset_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Right translation gives (c.f)(1)=f(c) and (c.f)(c)=f(c^2)=delta*f(1). Thus the actual induced action is conjugate to [[0,1],[delta,0]]. Its characteristic polynomial is X^2-C(delta). Equivalently its determinant polynomial is det(1-T*rho(c))=1-delta*T^2. The displayed characteristic polynomial uses the finite-free structure supplied by the coordinate equivalence, so no additional freeness hypothesis is assumed.

Evaluation at (1,c^-1) instead gives the conjugate matrix [[0,delta],[1,0]]. Multiplication by diag(1,delta) sends coordinates (f(1),f(c^-1)) to (f(1),f(c)). In characteristic two delta=1 permits a nonsemisimple swap, while the polynomial identity still holds. The first trace vanishes for every delta and therefore cannot recover this square parameter.

This is classical index-two representation theory and supplies an algebraic two-cycle factor. Identifying c with arithmetic Frobenius, taking the actual inertia-fixed Hom space, and matching split, inert and ramified Hecke Euler factors require additional arguments. No Hecke or Dedekind Riemann hypothesis, theta norm identity or one-sided prime estimate follows from this calculation.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/IndexTwoInduction.coindCoordinates`
- Truth anchor: `D5/S3/Zeros/Hecke/IndexTwoInduction.inducedCoordinates`
- Truth anchor: `D5/S3/Zeros/Hecke/IndexTwoInduction.induced_coset_charpoly`
- Truth anchor: `D5/S3/Zeros/Hecke/IndexTwoInduction.scalarCharacter`
