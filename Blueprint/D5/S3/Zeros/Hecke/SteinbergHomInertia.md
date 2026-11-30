# Steinberg Hom kernels with common inertia

## Abstract

The actual inertia-equivariant Steinberg Hom monodromy kernel has two Frobenius blocks.

Let k be a field, J a monoid, and rho and sigma representations of J on k-vector spaces U and V. Both doubled spaces carry diagonal inertia and lowering monodromy N(x,y)=(y,0). Inertia can be infinite or nonsemisimple. The calculation uses actual inertia intertwiners and requires no averaging.

**Definition 1.1 (The actual common-inertia kernel).**

$$\forall k \in \operatorname{Field}\left(\right), J \in \operatorname{Monoid}\left(\right), U \in \operatorname{VectorSpace}\left(k\right), V \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, J, U\right), sigma \in \operatorname{Representation}\left(k, J, V\right), T \in \operatorname{IntertwiningMap}\left(\operatorname{double}\left(rho\right), \operatorname{double}\left(sigma\right)\right),\; \operatorname{mem}\left(T, \operatorname{homKernel}\left(rho, sigma\right)\right) \Leftrightarrow \operatorname{compose}\left(\operatorname{lowering}\left(V\right), T\right) = \operatorname{compose}\left(T, \operatorname{lowering}\left(U\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/SteinbergHomInertia.homKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

K is the submodule of inertia-equivariant maps T:U squared -> V squared satisfying N_V T=T N_U. This is the inertia-fixed kernel of Hom monodromy. Taking Hom between the individual monodromy kernels gives a different space in general.

**Definition 1.2 (Both inertia-intertwining blocks are retained).**

$$\forall k \in \operatorname{Field}\left(\right), J \in \operatorname{Monoid}\left(\right), U \in \operatorname{VectorSpace}\left(k\right), V \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, J, U\right), sigma \in \operatorname{Representation}\left(k, J, V\right),\; \operatorname{LinearEquiv}\left(\operatorname{homKernel}\left(rho, sigma\right), \operatorname{Product}\left(\operatorname{IntertwiningMap}\left(rho, sigma\right), \operatorname{IntertwiningMap}\left(rho, sigma\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/SteinbergHomInertia.blockEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put M=Hom_J(U,V). The equivalence E:K -> M times M extracts the top-left and top-right blocks a and b. Its inverse is T_ab(x,y)=(a x+b y,a y). Indeed, writing T as four blocks, the equation N_V T=T N_U forces the bottom-left block to vanish and the bottom-right block to equal a. Inertia intertwining then says exactly that a and b belong to M. Reconstruction works in arbitrary dimension and characteristic.

Let theta be one automorphism of J, A an invertible linear operator on U, and B any linear endomorphism of V. Assume A rho(g)=rho(theta(g)) A and B sigma(g)=sigma(theta(g)) B for every g. Both covariance assumptions use the same theta; commutation with individual inertia operators is not assumed. Let c be a unit of k.

**Definition 1.3 (Frobenius on inertia intertwiners).**

$$\forall k \in \operatorname{Field}\left(\right), J \in \operatorname{Monoid}\left(\right), U \in \operatorname{VectorSpace}\left(k\right), V \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, J, U\right), sigma \in \operatorname{Representation}\left(k, J, V\right), theta \in \operatorname{MulAut}\left(J\right), A \in \operatorname{LinearAut}\left(k, U\right), B \in \operatorname{End}\left(k, V\right), a \in \operatorname{IntertwiningMap}\left(rho, sigma\right),\; \left(\forall g \in J,\; \operatorname{compose}\left(A, \operatorname{apply}\left(rho, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(rho, \operatorname{apply}\left(theta, g\right)\right), A\right) \land \operatorname{compose}\left(B, \operatorname{apply}\left(sigma, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(sigma, \operatorname{apply}\left(theta, g\right)\right), B\right)\right) \Rightarrow \operatorname{apply}\left(\operatorname{inertiaFrobenius}\left(rho, sigma, theta, A, B\right), a\right) = \operatorname{compose}\left(B, \operatorname{compose}\left(a, \operatorname{inverse}\left(A\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/SteinbergHomInertia.inertiaFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

H(a)=B a A inverse preserves M. Move rho(g) past A inverse using theta inverse, apply the intertwining relation for a, and then move sigma(theta inverse(g)) past B. Invertibility of B is unnecessary.

**Definition 1.4 (Restriction of the actual doubled Hom action).**

$$\forall k \in \operatorname{Field}\left(\right), J \in \operatorname{Monoid}\left(\right), U \in \operatorname{VectorSpace}\left(k\right), V \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, J, U\right), sigma \in \operatorname{Representation}\left(k, J, V\right), theta \in \operatorname{MulAut}\left(J\right), A \in \operatorname{LinearAut}\left(k, U\right), B \in \operatorname{End}\left(k, V\right), c \in \operatorname{Units}\left(k\right), T \in \operatorname{homKernel}\left(rho, sigma\right),\; \left(\forall g \in J,\; \operatorname{compose}\left(A, \operatorname{apply}\left(rho, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(rho, \operatorname{apply}\left(theta, g\right)\right), A\right) \land \operatorname{compose}\left(B, \operatorname{apply}\left(sigma, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(sigma, \operatorname{apply}\left(theta, g\right)\right), B\right)\right) \Rightarrow \operatorname{apply}\left(\operatorname{homFrobenius}\left(rho, sigma, theta, A, B, c\right), T\right) = \operatorname{compose}\left(\operatorname{targetDouble}\left(B, c\right), \operatorname{compose}\left(T, \operatorname{inverse}\left(\operatorname{sourceDouble}\left(A, c\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/SteinbergHomInertia.homFrobenius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use F_U(x,y)=(A x,c A y) and F_V(x,y)=(B x,c B y). The operator Phi is the restriction of T -> F_V T F_U inverse to K. Direct evaluation on T_ab gives T_(H(a),c inverse H(b)), proving stability of the actual kernel. Thus E conjugates Phi to H direct-sum c inverse H.

**Theorem 1.5 (The second Frobenius weight survives every power).**

$$\forall k \in \operatorname{Field}\left(\right), J \in \operatorname{Monoid}\left(\right), U \in \operatorname{VectorSpace}\left(k\right), V \in \operatorname{VectorSpace}\left(k\right), rho \in \operatorname{Representation}\left(k, J, U\right), sigma \in \operatorname{Representation}\left(k, J, V\right), theta \in \operatorname{MulAut}\left(J\right), A \in \operatorname{LinearAut}\left(k, U\right), B \in \operatorname{End}\left(k, V\right), c \in \operatorname{Units}\left(k\right), n \in \operatorname{Natural}\left(\right),\; \left(\left(\forall g \in J,\; \operatorname{compose}\left(A, \operatorname{apply}\left(rho, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(rho, \operatorname{apply}\left(theta, g\right)\right), A\right) \land \operatorname{compose}\left(B, \operatorname{apply}\left(sigma, g\right)\right) = \operatorname{compose}\left(\operatorname{apply}\left(sigma, \operatorname{apply}\left(theta, g\right)\right), B\right)\right) \land \left(\operatorname{FiniteDimensional}\left(k, U\right) \land \operatorname{FiniteDimensional}\left(k, V\right)\right)\right) \Rightarrow \operatorname{trace}\left(\operatorname{homKernel}\left(rho, sigma\right), \operatorname{pow}\left(\operatorname{homFrobenius}\left(rho, sigma, theta, A, B, c\right), n\right)\right) = \operatorname{mul}\left(\operatorname{add}\left(1, \operatorname{pow}\left(\operatorname{inverse}\left(c\right), n\right)\right), \operatorname{trace}\left(\operatorname{IntertwiningMap}\left(rho, sigma\right), \operatorname{pow}\left(\operatorname{inertiaFrobenius}\left(rho, sigma, theta, A, B\right), n\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/SteinbergHomInertia.steinberg_hom_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking powers of the constructed conjugacy gives H^n direct-sum c^(-n) H^n. Trace is invariant under conjugacy, additive on this product and linear under scaling. Hence tr(Phi^n)=(1+c^(-n))tr(H^n) for every natural n, including n=0 and zero-dimensional spaces.

For geometric Frobenius F N F inverse=q inverse N, set c=q. The resulting weight 1+q^(-n) is the length-two to length-two Steinberg Hom kernel. A common scalar centering on both doubled Frobenius operators cancels in their Hom action. Actual inertia intertwiners preserve the ramified contribution.

This local identity supplies one entry of a Weil-Deligne Hom trace calculation. It does not prove a global theta norm formula, arithmetic denominator control, a one-sided prime bound, zero noncancellation or Hecke, Dedekind, Artin or GL2 GRH.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/SteinbergHomInertia.blockEquiv`
- Truth anchor: `D5/S3/Zeros/Hecke/SteinbergHomInertia.homFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/SteinbergHomInertia.homKernel`
- Truth anchor: `D5/S3/Zeros/Hecke/SteinbergHomInertia.inertiaFrobenius`
- Truth anchor: `D5/S3/Zeros/Hecke/SteinbergHomInertia.steinberg_hom_trace`
