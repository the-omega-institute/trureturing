# Even-exponent Poisson isomorphism

## Abstract

The even-exponent sign substitutions give Poisson isomorphisms of the resonant real quotient.

Let u, v, x and y be the classes of H₁, H₂, X and Y in the real polynomial quotient Paper(n,m) with relation x²+y²=uⁿvᵐ. Gahramanov and Mammadov give two sign substitutions in Section 5.3, equations (28) and (29). Use the quotient bracket of sign s=−1 for the alternative structure and s=1 for the canonical structure. The displayed bracket leaves the proofs of positivity implicit.

**Theorem 1.1 (Isomorphism when an exponent is even).**

$$\forall n \in \mathrm{Nat},\; \forall m \in \mathrm{Nat},\; \left(\left(0 < n \land 0 < m\right) \land \left(\operatorname{Even}\left(n\right) \lor \operatorname{Even}\left(m\right)\right)\right) \Rightarrow \left(\forall omega \in \mathrm{Real},\; \exists e \in \operatorname{AlgEquiv}\left(\mathrm{Real}, \operatorname{Paper}\left(n, m\right), \operatorname{Paper}\left(n, m\right)\right),\; \forall f \in \operatorname{Paper}\left(n, m\right),\; \forall g \in \operatorname{Paper}\left(n, m\right),\; e\left(\operatorname{ham}\left(\operatorname{bracket}\left(\operatorname{paperPoisson}\left(n, m, omega, -1\right)\right), f, g\right)\right) = \operatorname{ham}\left(\operatorname{bracket}\left(\operatorname{paperPoisson}\left(n, m, omega, 1\right)\right), e\left(f\right), e\left(g\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Poisson/PaisPoissonEvenIsomorphism.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ilmar Gahramanov and Gulmammad Mammadov (2026). *Polynomial integrals and Poisson structures of the Pais-Uhlenbeck oscillator*. URL: <https://arxiv.org/abs/2611.17457v1>.

*Commentary.*

Write the substitution as u ↦ au, v ↦ −av, x ↦ x and y ↦ ay. Use a=1 when m is even and a=−1 when n is even. In both cases a²=1 and aⁿ(−a)ᵐ=1. The polynomial map into the quotient therefore sends the defining relation to zero, so it descends through the principal ideal. Its square fixes each generator and is the identity by quotient and polynomial extensionality.

For the pairs (u,v), (u,x), (v,x), (u,y), (v,y) the transported bracket values on the alternative generators are respectively 0, Ωay, −Ωay, −Ωx, Ωx, which agree with the canonical bracket on their images. For (x,y), positivity gives aⁿ⁻¹(−a)ᵐ⁻¹=−1. The linear factor nv−mu on the alternative side becomes −a(nv+mu), so their product contributes the factor a. The canonical bracket on x and ay has the same factor.

Skew symmetry and the vanishing diagonal give the whole generator table. Conjugate the canonical bracket through the inverse algebra equivalence and compare it with the alternative bracket. Each Hamiltonian pulls back along the quotient projection to a derivation on the polynomial ring with values in the quotient. Polynomial derivation extensionality and surjectivity extend the comparison in the second argument, and skew symmetry lets the same argument extend it in the first. The construction is uniform in every real frequency Ω, including Ω=0.

## References

- Truth anchor: `D5/S3/Geometry/Poisson/PaisPoissonEvenIsomorphism.result`
