# Cyclic monodromy kernels and Frobenius

## Abstract

A cyclic monodromy Hom kernel is reconstructed from its final column, with exact Frobenius conjugacy.

Let k be any field and V a k-vector space. Let N and B be endomorphisms of V, and let alpha and c be nonzero field elements. Assume N B = c B N. The source has basis e0,...,en, lowering monodromy J e0=0 and J ej=e(j-1), and diagonal Frobenius F ej=alpha c^j ej. The target monodromy N need not be nilpotent, and B need not be invertible.

**Definition 1.1 (The lowering source block).**

$$\forall k \in \operatorname{Field}\left(\right), n \in \operatorname{Natural}\left(\right),\; \operatorname{apply}\left(\operatorname{jordan}\left(k, n\right), \operatorname{basis}\left(k, n, 0\right)\right) = 0 \land \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{apply}\left(\operatorname{jordan}\left(k, n\right), \operatorname{basis}\left(k, n, \operatorname{succ}\left(i\right)\right)\right) = \operatorname{basis}\left(k, n, \operatorname{castSucc}\left(i\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.jordan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The source is the function space Fin(n+1) -> k with its standard basis. The block is defined by its action on that basis. In particular n=0 gives a one-dimensional source with zero monodromy.

**Definition 1.2 (Commutation defines the actual Hom kernel).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), n \in \operatorname{Natural}\left(\right), X \in \operatorname{LinearMap}\left(k, \operatorname{Function}\left(\operatorname{Fin}\left(\operatorname{succ}\left(n\right)\right), k\right), V\right),\; \operatorname{mem}\left(X, \operatorname{homKernel}\left(N, n\right)\right) \Leftrightarrow \operatorname{compose}\left(N, X\right) = \operatorname{compose}\left(X, \operatorname{jordan}\left(k, n\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.homKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

H is the submodule of actual k-linear maps X satisfying N X = X J. Equivalently it is the kernel of the Hom monodromy X -> N X-X J. It is not Hom(ker J,ker N).

**Definition 1.3 (The final column determines the whole intertwiner).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), n \in \operatorname{Natural}\left(\right), X \in \operatorname{homKernel}\left(N, n\right),\; \operatorname{underlying}\left(\operatorname{apply}\left(\operatorname{terminalEquiv}\left(N, n\right), X\right)\right) = \operatorname{apply}\left(X, \operatorname{basis}\left(k, n, n\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.terminalEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Terminal evaluation E maps H isomorphically onto K=ker(N^(n+1)). Its inverse sends v in K to the unique linear map with X ej=N^(n-j)v. Descending induction proves this reconstruction for every intertwiner. The boundary equation at e0 is exactly N^(n+1)v=0. This proves both surjectivity and injectivity, including when K is zero.

**Definition 1.4 (The source grading is invertible).**

$$\forall k \in \operatorname{Field}\left(\right), alpha \in \operatorname{Units}\left(k\right), c \in \operatorname{Units}\left(k\right), n \in \operatorname{Natural}\left(\right), j \in \operatorname{Fin}\left(\operatorname{succ}\left(n\right)\right),\; \operatorname{apply}\left(\operatorname{sourceFrobenius}\left(alpha, c, n\right), \operatorname{basis}\left(k, n, j\right)\right) = \operatorname{smul}\left(\operatorname{mul}\left(alpha, \operatorname{pow}\left(c, j\right)\right), \operatorname{basis}\left(k, n, j\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.sourceFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

F is a linear equivalence: its inverse multiplies ej by (alpha c^j)^-1. Both parameters are units, so these formulas hold in arbitrary characteristic. The source covariance is J F = c F J.

**Definition 1.5 (Frobenius acts before taking a polynomial).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), alpha \in \operatorname{Units}\left(k\right), c \in \operatorname{Units}\left(k\right), n \in \operatorname{Natural}\left(\right), X \in \operatorname{homKernel}\left(N, n\right),\; \operatorname{compose}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{compose}\left(B, N\right)\right) \Rightarrow \operatorname{underlying}\left(\operatorname{apply}\left(\operatorname{homFrobenius}\left(N, B, alpha, c, n\right), X\right)\right) = \operatorname{compose}\left(B, \operatorname{compose}\left(X, \operatorname{inverse}\left(\operatorname{sourceFrobenius}\left(alpha, c, n\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.homFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The operator Phi on H is the actual Hom action X -> B X F^-1. The two covariance identities imply that this map preserves H.

**Definition 1.6 (The target power kernel retains the final source weight).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), alpha \in \operatorname{Units}\left(k\right), c \in \operatorname{Units}\left(k\right), n \in \operatorname{Natural}\left(\right),\; \operatorname{compose}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{compose}\left(B, N\right)\right) \Rightarrow \operatorname{kernelFrobenius}\left(N, B, alpha, c, n\right) = \operatorname{smul}\left(\operatorname{inverse}\left(\operatorname{mul}\left(alpha, \operatorname{pow}\left(c, n\right)\right)\right), \operatorname{restrict}\left(B, \operatorname{kernel}\left(\operatorname{pow}\left(N, \operatorname{succ}\left(n\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/MonodromyHomKernel.kernelFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The operator Psi is (alpha c^n)^-1 times B restricted to K. Repeated covariance gives N^m B=c^m B N^m, proving that B preserves K. The inverse final source eigenvalue is essential to the normalization.

**Theorem 1.7 (Terminal evaluation conjugates Frobenius and preserves the polynomial).**

$$\forall k \in \operatorname{Field}\left(\right), V \in \operatorname{VectorSpace}\left(k\right), N \in \operatorname{End}\left(k, V\right), B \in \operatorname{End}\left(k, V\right), alpha \in \operatorname{Units}\left(k\right), c \in \operatorname{Units}\left(k\right), n \in \operatorname{Natural}\left(\right),\; \operatorname{compose}\left(N, B\right) = \operatorname{smul}\left(c, \operatorname{compose}\left(B, N\right)\right) \Rightarrow \left(\operatorname{conjugate}\left(\operatorname{terminalEquiv}\left(N, n\right), \operatorname{homFrobenius}\left(N, B, alpha, c, n\right)\right) = \operatorname{kernelFrobenius}\left(N, B, alpha, c, n\right) \land \left(\operatorname{FiniteDimensional}\left(k, V\right) \Rightarrow \operatorname{charpoly}\left(\operatorname{homFrobenius}\left(N, B, alpha, c, n\right)\right) = \operatorname{charpoly}\left(\operatorname{kernelFrobenius}\left(N, B, alpha, c, n\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/MonodromyHomKernel.hom_frobenius_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For v=X en, the final column of B X F^-1 is (alpha c^n)^-1 Bv. Thus E Phi E^-1=Psi as operators. Their characteristic polynomials agree by Mathlib's conjugacy invariance. Finite dimensionality is used for this polynomial clause; the reconstruction itself works in an arbitrary target vector space.

For a centered block of length a=n+1 with parameter u, set alpha=u^(-n) and c=u^2. The transported operator is u^(-n)B on ker(N^a). If the target is another centered block of length b, a basis of this kernel would give eigenvalues u^(2r-a-b), 1<=r<=min(a,b). The present theorem proves the kernel transport; it does not construct that target basis or prove the explicit product formula.

This is algebraic preparation for Weil-Deligne local factors beyond finite-order Artin parameters. Inertia must still be imposed on the actual Hom monodromy kernel. Arithmetic realization, target-preserving theta norms, global one-sided prime estimates and auxiliary-zero control remain additional requirements. No Hecke, Dedekind or GL2 GRH conclusion follows from this conjugacy alone.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.homFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.homKernel`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.hom_frobenius_transport`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.jordan`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.kernelFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.sourceFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/MonodromyHomKernel.terminalEquiv`
