# Sign self-twists preserve ramified local factors

## Abstract

The standard S3 representation and its sign twist have identical Frobenius characteristic polynomials on inertia invariants.

Let rho be the rational standard representation of S3 on the augmentation basis e0-e2, e1-e2. Write epsilon for the sign character embedded in Q. The matrix J = [[1,2],[-2,-1]] satisfies J rho(s) = epsilon(s) rho(s) J for every s. Since J squared is -3 times the identity, its inverse is -J/3.

**Definition 1.1 (The sign twist multiplies the actual standard action).**

$$\forall s \in \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right),\; \operatorname{sigma}\left(s\right) = \operatorname{smul}\left(\operatorname{epsilon}\left(s\right), \operatorname{rho}\left(s\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.signTwist` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar epsilon(s) is the integer unit sign(s), cast through Z into Q. The scalar and the standard action are multiplicative, so sigma is a representation.

**Definition 1.2 (An element normalizing the inertia image acts on inertia invariants).**

$$\forall G \in \operatorname{Group}\left(\right), r \in \operatorname{Representation}\left(\mathbb{Q}, \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right), \operatorname{Function}\left(\operatorname{Fin}\left(2\right), \mathbb{Q}\right)\right), pi \in \operatorname{Hom}\left(G, \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right)\right), I \in \operatorname{Subgroup}\left(G\right), phi \in G,\; \operatorname{normalizes}\left(\operatorname{pi}\left(phi\right), \operatorname{image}\left(pi, I\right)\right) \Rightarrow \left(\forall v \in \operatorname{Inv}\left(\operatorname{compose}\left(r, pi\right), I\right),\; \operatorname{Frob}\left(r, pi, I, phi, v\right) = \operatorname{act}\left(r, \operatorname{pi}\left(phi\right), v\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.inertiaFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here Inv(r composed with pi,I) is Mathlib's invariant submodule of the restriction of the pullback action to I. The group G and its subgroup I are arbitrary. The hypothesis says that pi(phi) normalizes pi(I); it does not require phi to normalize I. For each i in I, the conjugate pi(phi)^-1 pi(i) pi(phi) is pi(j) for some j in I. This proves that r(pi(phi)) preserves the invariant subspace, defining Frob(r,pi,I,phi).

**Theorem 1.3 (The two inertia Frobenius characteristic polynomials agree).**

$$\forall G \in \operatorname{Group}\left(\right), pi \in \operatorname{Hom}\left(G, \operatorname{Perm}\left(\operatorname{Fin}\left(3\right)\right)\right), I \in \operatorname{Subgroup}\left(G\right), phi \in G,\; \operatorname{normalizes}\left(\operatorname{pi}\left(phi\right), \operatorname{image}\left(pi, I\right)\right) \Rightarrow \operatorname{charpoly}\left(\operatorname{Frob}\left(rho, pi, I, phi\right)\right) = \operatorname{charpoly}\left(\operatorname{Frob}\left(sigma, pi, I, phi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.inertia_frobenius_charpoly_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map pi is any group homomorphism G -> S3. Neither pi nor the inertia action is required to be surjective or trivial. The map J restricts to an isomorphism from Inv(rho composed with pi,I) to Inv(sigma composed with pi,I): sigma(pi(i)) Jv = J rho(pi(i))v = Jv. Its inverse gives surjectivity, including when the invariant spaces have dimension zero. The same identity for phi conjugates the two restricted Frobenius endomorphisms. Their characteristic polynomials agree by conjugacy invariance.

When G, I and phi are realized as decomposition, inertia and Frobenius data of an S3 Artin representation, this conjugacy preserves the full local determinant factor det(1-T Frob), including ramified primes. The invariant subspaces themselves may differ: for the transposition swapping 0 and 1, the ordinary invariant line is Q(1,1), whereas the sign-twisted line is Q(1,-1). Multiplication by a totalized ramified Dirichlet value does not represent this change of invariant subspace.

The Artin interpretation is classical; see Kedlaya, Notes on analytic number theory, Section 22.2, https://kskedlaya.org/ant/chap-artin.html. A number-field realization and the analytic theta-lift and prime-sum estimates remain separate obligations. The self-twist cannot be distinguished by its full local Euler factors, and no zero-location or beyond-Dirichlet GRH conclusion follows from this algebraic equality.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.inertiaFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.inertia_frobenius_charpoly_eq`
- Truth anchor: `D5/S3/Zeros/Hecke/S3InertiaSelfTwist.signTwist`
- Dependency: [D5/S3/Zeros/Hecke/S3MaskCriterion](S3MaskCriterion.md)
