# Dihedral Hom decompositions retain ramified factors

## Abstract

The explicit dihedral Hom decomposition transports actual inertia invariants and factors their Frobenius characteristic polynomial.

Let k be any field and m any natural number, including zero. Write Dm for Mathlib's DihedralGroup m, whose elements are rotations r(i) and reflections sr(i)=s*r(i), with i in ZMod m. A cyclic character is a homomorphism from Multiplicative(ZMod m) to the units of k. For such a character chi, write a=chi(i); then chi(-i)=a^-1. No primitivity or nontriviality is assumed.

**Definition 1.1 (A cyclic character defines the actual two-dimensional action).**

$$\forall k \in \operatorname{Field}\left(\right), m \in \operatorname{Nat}\left(\right), chi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(m\right)\right), \operatorname{Units}\left(k\right)\right), g \in \operatorname{DihedralGroup}\left(m\right),\; \operatorname{rho}\left(chi, g\right) = \operatorname{toLin}\left(\operatorname{A}\left(chi, g\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/DihedralHomInertia.dihedralRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier is Fin 2 -> k. The matrix A(chi,r(i)) is diag(a,a^-1), and A(chi,sr(i)) is [[0,a^-1],[a,0]]. The four constructor products verify the representation laws. For m=0 the cyclic parameter is Z and Dm is the infinite dihedral group.

**Definition 1.2 (An image normalizer acts on actual inertia invariants).**

$$\forall k \in \operatorname{Field}\left(\right), G \in \operatorname{Group}\left(\right), H \in \operatorname{Group}\left(\right), W \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, H, W\right), pi \in \operatorname{Hom}\left(G, H\right), I \in \operatorname{Subgroup}\left(G\right), phi \in G,\; \operatorname{normalizes}\left(\operatorname{pi}\left(phi\right), \operatorname{image}\left(pi, I\right)\right) \Rightarrow \left(\forall v \in \operatorname{Inv}\left(rho, pi, I\right),\; \operatorname{Frob}\left(rho, pi, I, phi, v\right) = \operatorname{act}\left(rho, \operatorname{pi}\left(phi\right), v\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/DihedralHomInertia.inertiaFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Inv(rho,pi,I) is the invariant submodule of rho pulled back by pi and restricted to I. For i in I, image normalization writes pi(phi)^-1*pi(i)*pi(phi)=pi(j) for some j in I. Thus rho(pi(phi)) preserves this submodule. Neither I nor G must be finite, and phi need not normalize I itself.

**Theorem 1.3 (The Hom Frobenius polynomial is the product of two induced factors).**

$$\forall k \in \operatorname{Field}\left(\right), m \in \operatorname{Nat}\left(\right), G \in \operatorname{Group}\left(\right), chi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(m\right)\right), \operatorname{Units}\left(k\right)\right), psi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(m\right)\right), \operatorname{Units}\left(k\right)\right), pi \in \operatorname{Hom}\left(G, \operatorname{DihedralGroup}\left(m\right)\right), I \in \operatorname{Subgroup}\left(G\right), phi \in G,\; \operatorname{normalizes}\left(\operatorname{pi}\left(phi\right), \operatorname{image}\left(pi, I\right)\right) \Rightarrow \operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{HomAction}\left(\operatorname{rho}\left(psi\right), \operatorname{rho}\left(chi\right)\right), pi, I, phi\right)\right) = \operatorname{mul}\left(\operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{rho}\left(\operatorname{div}\left(chi, psi\right)\right), pi, I, phi\right)\right), \operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{rho}\left(\operatorname{mul}\left(chi, psi\right)\right), pi, I, phi\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/DihedralHomInertia.inertia_hom_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

HomAction(rho(psi),rho(chi)) is Mathlib's genuine linHom action X -> rho(chi)(g)*X*rho(psi)(g^-1), on all linear maps k^2 -> k^2. The coordinate map C(X)=((X00,X11),(X01,X10)) is a linear equivalence, with inverse ((d0,d1),(o0,o1)) -> [[d0,o0],[o1,d1]]. A rotation acts on the diagonal pair through chi/psi and on the off-diagonal pair through chi*psi; the reflection formulas have the same two actions. This constructs the equivariant decomposition.

Equivariance restricts C to a linear equivalence from the actual Hom inertia invariants to the product of the two induced invariant spaces. Its inverse preserves fixed vectors by injectivity of C. For any phi satisfying image normalization, this restricted map conjugates Frobenius to the product endomorphism. Conjugacy invariance and the characteristic polynomial of a product endomorphism give the displayed identity. Zero-dimensional invariant spaces contribute 1.

The carrier is not Hom of the two invariant spaces. When the inertia image is generated by s=sr(0), the latter has dimension one, whereas the fixed matrices in the actual Hom are [[x,y],[y,x]], of dimension two. No averaging over inertia is used; characteristic two is allowed.

For an odd-order finite character theta, a square root eta in its cyclic character group makes End(rho(eta)) isomorphic to rho(1) + rho(theta). When the field has characteristic different from two, rho(1) splits as the trivial and quadratic sign representations. This is the classical dihedral tensor identity, also used by Duke and Li, Harmonic Maass forms of weight one, Proposition 3.1, https://www.math.ucla.edu/~wdduke/preprints/weight%20one.pdf. The present theorem supplies the explicit invariant-space transport for its local factors; it asserts no positivity or prime-sum bound. Arithmetic realization, target-preserving theta norms and the uniform analytic estimates needed beyond Dirichlet GRH remain separate obligations.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/DihedralHomInertia.dihedralRepresentation`
- Truth anchor: `D5/S3/Zeros/Hecke/DihedralHomInertia.inertiaFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/DihedralHomInertia.inertia_hom_charpoly`
