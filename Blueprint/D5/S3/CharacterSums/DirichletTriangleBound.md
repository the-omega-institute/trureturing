# Finite-height character bounds

## Abstract

Finite-height triangular character bounds

**Theorem 1.1 (The quantitative finite-height estimate).**

$$\forall q \in \mathbb{N} ,\; \forall chi \in \operatorname{characters} \left(q\right),\; \forall x \in \mathbb{R} ,\; \forall T \in \mathbb{R} ,\; \operatorname{admissible} \left(q, chi, x, T\right) \Rightarrow \operatorname{norm} \left(\operatorname{S} \left(chi, x\right)\right) \le \left(2 \cdot \operatorname{sqrt} \left(x\right) + 4 + \frac{2}{x}\right) \cdot \operatorname{P} \left(chi\right) + \left(x + 2 + \frac{3}{x}\right) \cdot \operatorname{tail} \left(q, T\right) + \left(1 - \frac{1}{x}\right) \cdot \operatorname{norm} \left(\operatorname{ell} \left(chi\right)\right) + \operatorname{norm} \left(\operatorname{c} \left(chi, x\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleBound.characterTriangle_finite_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set characters(q) consists of complex Dirichlet characters modulo q. The condition admissible(q,chi,x,T) means that q is nonzero, chi is primitive and nonprincipal, x is at least one, T>32, and L(s,chi) has no zero with Re(s)>1/2 and absolute imaginary part at most T. Write S(chi,x)=characterTriangle(chi,x) and tail(q,T)=tailBound(q,T). P is the real completed logarithmic derivative at two; ell is the ordinary logarithmic derivative at two. The correction c is the full parity correction in the explicit formula. The bound retains both actual endpoint terms. Reflection sends rho to one minus its conjugate, preserving its imaginary part. Thus every zero with absolute height at most T is on the critical line. The high tail has strictly greater height than T. Zeros are indexed by distinct location with actual analytic multiplicity. The completed vertical estimate supplies the Poisson envelope with effective conductor equal to q; no conductor enlargement is suppressed.

**Theorem 1.2 (The primitive-character endpoint).**

$$\forall p \in \mathbb{N} ,\; \forall chi \in \operatorname{characters} \left(p\right),\; \operatorname{primitiveadmissible} \left(p, chi\right) \Rightarrow \operatorname{norm} \left(\operatorname{S} \left(chi, p\right)\right) \le \frac{165458}{111375} \cdot \operatorname{sqrt} \left(p\right) \cdot \operatorname{log} \left(p\right) - \frac{1}{p}$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/DirichletTriangleBound.characterTriangle_prime_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition primitiveadmissible(p,chi) means that p is at least 10000, chi is a primitive complex Dirichlet character modulo p, and L(s,chi) has no zero with Re(s)>1/2 and absolute imaginary part at most four square roots of p. These conditions imply that p is nonzero and chi is nonprincipal. With S as above, they imply the displayed estimate. Its rational coefficient is strictly below three halves, with gap 3209/222750. The finite rational budget combines the full positive Poisson mass, the ordinary reciprocal-square tail and the parity correction. Strictness comes from this positive rational gap, rather than a strict inequality passed from finite sums to an infinite tail. These are uniform analytic inequalities over an unbounded domain.

## References

- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleBound.characterTriangle_finite_height`
- Truth anchor: `D5/S3/CharacterSums/DirichletTriangleBound.characterTriangle_prime_bound`
- Dependency: [D5/S3/Analytic/Resolvent/PoissonKernelTail](../Analytic/Resolvent/PoissonKernelTail.md)
- Dependency: [D5/S3/CharacterSums/DirichletTriangleExplicit](DirichletTriangleExplicit.md)
- Dependency: [D5/S3/CharacterSums/DirichletZeroBounds](DirichletZeroBounds.md)
