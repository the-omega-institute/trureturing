# Primitive Frobenius factors from the monodromy filtration

## Abstract

Successive power kernels carry a canonical lowering map, whose inverse-scalar Frobenius covariance gives the primitive characteristic-polynomial recursion.

Let k be any field, V a k-vector space, and N an endomorphism. For every natural number s write K(N,s)=ker(N^s), so K(N,0)=0. The indices below start at zero: G(N,r)=K(N,r+1)/K(N,r). In this quotient the denominator means the inverse image of K(N,r) under the inclusion K(N,r+1) -> V. Thus the carriers are actual nested submodule quotients.

**Definition 1.1 (The graded carrier uses adjacent power kernels).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), r \in \operatorname{Nat}\left(\right),\; \operatorname{G}\left(N, r\right) = \operatorname{quotient}\left(\operatorname{K}\left(N, \operatorname{succ}\left(r\right)\right), \operatorname{comap}\left(\operatorname{K}\left(N, r\right), \operatorname{subtype}\left(\operatorname{K}\left(N, \operatorname{succ}\left(r\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.gradedKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The notation G(N,r) denotes gradedKernel N r. A vector v in K(N,r+1) represents a class denoted class(G(N,r),v). This definition needs neither finite dimension nor nilpotence of N.

**Definition 1.2 (Covariance induces the graded Frobenius action).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), c \in \operatorname{Units}\left(k\right), r \in \operatorname{Nat}\left(\right),\; \operatorname{comp}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{comp}\left(B, N\right)\right) \Rightarrow \left(\forall v \in \operatorname{K}\left(N, \operatorname{succ}\left(r\right)\right),\; \operatorname{apply}\left(\operatorname{g}\left(N, B, c, r\right), \operatorname{class}\left(\operatorname{G}\left(N, r\right), v\right)\right) = \operatorname{class}\left(\operatorname{G}\left(N, r\right), \operatorname{apply}\left(B, v\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.gradedFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here c is a unit of k and N*B=c*(B*N). The notation g(N,B,c,r) denotes gradedFrobenius, and products of endomorphisms mean composition. Iterating covariance gives N^s*B=c^s*(B*N^s), hence B preserves every power kernel and its adjacent denominator. The induced action is therefore [v] -> [Bv]. The cyclic-source kernel action MonodromyHomKernel.kernelFrobenius has scalar (alpha*c^n)^-1; taking alpha=(c^n)^-1 makes it exactly B on K(N,n+1), which supplies power-kernel preservation here. The defining covariance proof is an explicit hypothesis in the displayed implication.

**Definition 1.3 (Monodromy lowers the graded index).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), r \in \operatorname{Nat}\left(\right), v \in \operatorname{K}\left(N, \operatorname{succ}\left(\operatorname{succ}\left(r\right)\right)\right),\; \operatorname{apply}\left(\operatorname{nu}\left(N, r\right), \operatorname{class}\left(\operatorname{G}\left(N, \operatorname{succ}\left(r\right)\right), v\right)\right) = \operatorname{class}\left(\operatorname{G}\left(N, r\right), \operatorname{apply}\left(N, v\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.lowering` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The map nu(N,r)=lowering N r sends G(N,r+1) to G(N,r). It is well-defined because N maps K(N,r+2) into K(N,r+1) and K(N,r+1) into K(N,r). If Nv belongs to K(N,r), then N^(r+1)v=0, so v belongs to K(N,r+1). This representative test proves injectivity.

**Definition 1.4 (The primitive action retains the quotient by the lowering image).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), c \in \operatorname{Units}\left(k\right), r \in \operatorname{Nat}\left(\right),\; \operatorname{comp}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{comp}\left(B, N\right)\right) \Rightarrow \left(\forall x \in \operatorname{G}\left(N, r\right),\; \operatorname{apply}\left(\operatorname{p}\left(N, B, c, r\right), \operatorname{class}\left(\operatorname{quotient}\left(\operatorname{G}\left(N, r\right), \operatorname{range}\left(\operatorname{nu}\left(N, r\right)\right)\right), x\right)\right) = \operatorname{class}\left(\operatorname{quotient}\left(\operatorname{G}\left(N, r\right), \operatorname{range}\left(\operatorname{nu}\left(N, r\right)\right)\right), \operatorname{apply}\left(\operatorname{g}\left(N, B, c, r\right), x\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.primitiveFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write P(N,r)=G(N,r)/range(nu(N,r)) and let p(N,B,c,r) denote primitiveFrobenius. These are the primitive quotient and its actual induced B-action. Covariance gives g(N,B,c,r)*nu(N,r)=nu(N,r)*(c^-1*g(N,B,c,r+1)), so the lowering image is stable. No Frobenius-equivariant splitting is required.

**Theorem 1.5 (The next graded piece contributes with the inverse scalar).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), c \in \operatorname{Units}\left(k\right), r \in \operatorname{Nat}\left(\right),\; \operatorname{FiniteDimensional}\left(k, V\right) \Rightarrow \left(\operatorname{comp}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{comp}\left(B, N\right)\right) \Rightarrow \left(\operatorname{Injective}\left(\operatorname{nu}\left(N, r\right)\right) \land \left(\operatorname{comp}\left(\operatorname{g}\left(N, B, c, r\right), \operatorname{nu}\left(N, r\right)\right) = \operatorname{comp}\left(\operatorname{nu}\left(N, r\right), \operatorname{smul}\left(\operatorname{inv}\left(c\right), \operatorname{g}\left(N, B, c, \operatorname{succ}\left(r\right)\right)\right)\right) \land \operatorname{charpoly}\left(\operatorname{g}\left(N, B, c, r\right)\right) = \operatorname{mul}\left(\operatorname{charpoly}\left(\operatorname{smul}\left(\operatorname{inv}\left(c\right), \operatorname{g}\left(N, B, c, \operatorname{succ}\left(r\right)\right)\right)\right), \operatorname{charpoly}\left(\operatorname{p}\left(N, B, c, r\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.graded_charpoly_recursion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite-dimensional V, the displayed three conclusions hold for every natural r: nu(N,r) is injective, its covariance scalar is c^-1, and the characteristic polynomial of g(N,B,c,r) is the product of the characteristic polynomials of c^-1*g(N,B,c,r+1) and p(N,B,c,r). Scaling occurs on the endomorphism itself; the formula does not replace it by an unweighted variable substitution.

Choose a basis of the stable lowering image and a basis of its quotient, and lift the latter basis to G(N,r). The resulting matrix is upper triangular in two blocks. Its off-diagonal block can be nonzero, so this determinant factorization also applies to nonsplit Frobenius extensions. Injective lowering identifies the first diagonal block with c^-1 times the next graded action; the second is the primitive quotient action.

Nilpotence of N and invertibility of B are not assumed, and arbitrary characteristic is allowed. Zero-dimensional pieces contribute the constant polynomial 1. For a unit q and invertible geometric Frobenius B satisfying B*N*B^-1=q^-1*N, the covariance parameter in this statement is c=q. Iterating the recursion, passing to finite inertia invariants, and global theta-lift or prime-sum estimates require additional arguments.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.gradedFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.gradedKernel`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.graded_charpoly_recursion`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.lowering`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyKernelFiltration.primitiveFrobenius`
- Dependency: [D5/S3/Zeros/Hecke/MonodromyHomKernel](MonodromyHomKernel.md)
