# Nonsplit quaternion local factors

## Abstract

Quaternion Hom decompositions retain the square parameter on actual inertia invariants.

Let k be any field and n any natural number. Write Qn for Mathlib's QuaternionGroup n. Its elements are a(i) and xa(i)=c*a(i), with i in ZMod(2*n), c*a(i)*c^-1=a(-i) and c^2=a(n). A cyclic character chi takes values in k's units. Put delta_chi=chi(n); its square is one, but it need not be one. No nonzero-n or characteristic restriction is imposed.

**Definition 1.1 (A cyclic character retains the central square).**

$$\forall k \in \operatorname{Field}\left(\right), n \in \operatorname{Nat}\left(\right), chi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(\operatorname{mul}\left(2, n\right)\right)\right), \operatorname{Units}\left(k\right)\right), g \in \operatorname{QuaternionGroup}\left(n\right),\; \operatorname{rho}\left(chi, g\right) = \operatorname{toLin}\left(\operatorname{A}\left(chi, g\right)\right)$$

*Formalization.* `D5/S3/Zeros/Hecke/QuaternionHomInertia.quaternionRepresentation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier is Fin 2 -> k. Write z=chi(i). The matrix A(chi,a(i)) is diag(z,z^-1), and A(chi,xa(i)) is [[0,delta_chi*z^-1],[z,0]]. Thus rho(chi)(c)^2=delta_chi*Id. The four constructor products give the representation laws, including the central square in the product of two xa-elements. At n=0 the group is infinite dihedral; n=1 is allowed.

**Theorem 1.2 (The Hom Frobenius polynomial is the product of two induced factors).**

$$\forall k \in \operatorname{Field}\left(\right), n \in \operatorname{Nat}\left(\right), G \in \operatorname{Group}\left(\right), chi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(\operatorname{mul}\left(2, n\right)\right)\right), \operatorname{Units}\left(k\right)\right), psi \in \operatorname{Hom}\left(\operatorname{Multiplicative}\left(\operatorname{ZMod}\left(\operatorname{mul}\left(2, n\right)\right)\right), \operatorname{Units}\left(k\right)\right), pi \in \operatorname{Hom}\left(G, \operatorname{QuaternionGroup}\left(n\right)\right), I \in \operatorname{Subgroup}\left(G\right), phi \in G,\; \operatorname{normalizes}\left(\operatorname{pi}\left(phi\right), \operatorname{image}\left(pi, I\right)\right) \Rightarrow \operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{HomAction}\left(\operatorname{rho}\left(psi\right), \operatorname{rho}\left(chi\right)\right), pi, I, phi\right)\right) = \operatorname{mul}\left(\operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{rho}\left(\operatorname{div}\left(chi, psi\right)\right), pi, I, phi\right)\right), \operatorname{charpoly}\left(\operatorname{Frob}\left(\operatorname{rho}\left(\operatorname{mul}\left(chi, psi\right)\right), pi, I, phi\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Hecke/QuaternionHomInertia.inertia_hom_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

HomAction(rho(psi),rho(chi)) is the ordinary action X -> rho(chi)(g)*X*rho(psi)(g^-1). Let d=delta_psi. The linear equivalence F_d(X)=((X00,X11),(X01,d*X10)) has inverse ((u,v),(x,y)) -> [[u,x],[d^-1*y,v]]. On a(i), the first pair has diagonal entries (chi/psi)(i) and (chi/psi)(i)^-1; the second has diagonal entries (chi*psi)(i) and (chi*psi)(i)^-1. For c, write e=delta_chi. Its Hom action sends X to [[e*d^-1*X11,e*X10],[d^-1*X01,X00]]. Applying F_d gives the two constituent c-actions with parameters e/d and e*d, respectively. The relation d^2=1 verifies the second pair; e=d is not assumed.

For an arbitrary group G, homomorphism pi:G->Qn, subgroup I and element phi, assume pi(phi) normalizes pi(I). Frob denotes DihedralHomInertia.inertiaFrobenius on the actual I-fixed submodule of the pulled-back representation. Equivariance of F_d restricts it to these invariant spaces and conjugates the Hom Frobenius to the product Frobenius. Characteristic polynomials therefore multiply as displayed. Inertia need not be finite and no averaging is used. Zero-dimensional constituent invariant spaces contribute polynomial one.

Actual Hom invariants cannot be replaced by Hom of the input invariants. Over the complex numbers, for Q8 take chi=psi with chi(1)=i, so both square parameters are -1; central inertia acts by minus the identity on each input, while its conjugation action fixes every endomorphism. The unscaled dihedral entry map also fails: conjugation by [[0,-1],[1,0]] sends E01 to -E10, so the factor d in F_d is necessary.

This is the classical index-two induced-Hom identity with an explicit cocycle-aware realization. The two output square parameters remain part of the ordinary representations; they are not a projective multiplier. It provides a local ingredient for induced Hecke and Artin factors. An abstract quaternion extension is not automatically a global imaginary-quadratic Artin realization: genuine complex conjugation splits finite quotients retaining that quadratic field. No arithmetic realization, target-preserving theta norm or centered one-sided prime estimate follows from this polynomial identity.

## References

- Truth anchor: `D5/S3/Zeros/Hecke/QuaternionHomInertia.inertia_hom_charpoly`
- Truth anchor: `D5/S3/Zeros/Hecke/QuaternionHomInertia.quaternionRepresentation`
- Dependency: [D5/S3/Zeros/Hecke/DihedralHomInertia](DihedralHomInertia.md)
