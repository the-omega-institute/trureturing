# Projective transport of scalar intersections

## Abstract

Projective changes of multiplier preserve scalar-intersection dimensions.

**Definition 1.1 (The scalar-intersection subspace).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] [\operatorname{Algebra}\left(F, K\right)] \forall U \in \operatorname{Submodule}\left(F, K\right),\; \forall z \in K,\; \operatorname{multiplierSubspace}\left(U, z\right) = \operatorname{inf}\left(U, \operatorname{comap}\left(U, \operatorname{mulLeft}\left(F, z\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.multiplierSubspace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a subspace U of the field extension K/F, V(z) consists of the vectors x in U for which zx is also in U. It is U intersected with the preimage of U under multiplication by z.

**Definition 1.2 (The denominator transport).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] [\operatorname{Algebra}\left(F, K\right)] \forall U \in \operatorname{Submodule}\left(F, K\right),\; \forall z \in K,\; \forall a \in F,\; \forall b \in F,\; \forall c \in F,\; \forall e \in F,\; a \cdot e - b \cdot c \ne 0 \Rightarrow \left(\operatorname{smul}\left(c, z\right) + \operatorname{algebraMap}\left(F, K, e\right) \ne 0 \Rightarrow \operatorname{projectiveMultiplierEquiv}\left(U, z, a, b, c, e\right): \operatorname{LinearEquiv}\left(F, \operatorname{multiplierSubspace}\left(U, z\right), \operatorname{multiplierSubspace}\left(U, \frac{\operatorname{smul}\left(a, z\right) + \operatorname{algebraMap}\left(F, K, b\right)}{\operatorname{smul}\left(c, z\right) + \operatorname{algebraMap}\left(F, K, e\right)}\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.projectiveMultiplierEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let d = ae − bc, u = cz + e, and t = (az + b)/u, with the coefficients embedded from F into K. When d and u are nonzero, multiplication by u restricts to an F-linear equivalence V(z) to V(t). Its inverse is multiplication by u inverse. For y = ux, one has ty = a(zx) + bx. Conversely, ay − c(ty) = dx and e(ty) − by = d(zx). Closure under F-linear combinations and cancellation of the nonzero F-scalar d recover x and zx in U.

**Theorem 1.3 (The multiplication formula and dimension invariance).**

$$\forall F \in \operatorname{Type},\; [\operatorname{Field}\left(F\right)] \forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] [\operatorname{Algebra}\left(F, K\right)] \forall U \in \operatorname{Submodule}\left(F, K\right),\; \forall z \in K,\; \forall a \in F,\; \forall b \in F,\; \forall c \in F,\; \forall e \in F,\; a \cdot e - b \cdot c \ne 0 \Rightarrow \left(\operatorname{smul}\left(c, z\right) + \operatorname{algebraMap}\left(F, K, e\right) \ne 0 \Rightarrow \left(\left(\forall x \in \operatorname{multiplierSubspace}\left(U, z\right),\; \operatorname{coe}\left(\operatorname{projectiveMultiplierEquiv}\left(U, z, a, b, c, e\right)\left(x\right)\right) = \left(\operatorname{smul}\left(c, z\right) + \operatorname{algebraMap}\left(F, K, e\right)\right) \cdot \operatorname{coe}\left(x\right)\right) \land \operatorname{finrank}\left(F, \operatorname{multiplierSubspace}\left(U, z\right)\right) = \operatorname{finrank}\left(F, \operatorname{multiplierSubspace}\left(U, \frac{\operatorname{smul}\left(a, z\right) + \operatorname{algebraMap}\left(F, K, b\right)}{\operatorname{smul}\left(c, z\right) + \operatorname{algebraMap}\left(F, K, e\right)}\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.projective_multiplier_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The restricted equivalence sends x to (cz + e)x, so these scalar-intersection subspaces have equal finrank throughout each defined projective change of multiplier. The statement needs no finiteness assumption; for infinite-dimensional spaces finrank uses the library convention. In a finite extension this is the ordinary dimension equality. This is a reduction of the multiplier search associated with the cyclic orbit-code existence question in arXiv:2501.03802v1, Section 9(2), https://arxiv.org/html/2501.03802v1#S9. It does not establish existence of the codes in the remaining cases.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.multiplierSubspace`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.projectiveMultiplierEquiv`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ProjectiveMultiplierTransport.projective_multiplier_transport`
