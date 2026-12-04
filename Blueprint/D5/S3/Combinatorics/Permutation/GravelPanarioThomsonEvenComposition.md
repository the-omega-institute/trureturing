# Even-dimensional compositions of Gravel, Panario, and Thomson

## Abstract

The prescribed residue composition in even dimension has multiple cycles.

Conjecture 1 in arXiv:1809.03551v3, §4.1, concerns the composition in equation (3). For a monic irreducible binary modulus Q of degree n, the coefficient vector a represents the class of Pₐ = ∑ᵢ aᵢXⁱ in the quotient by Q. Round k returns the coefficients of the remainder of (Pₐ + Pᵦ) raised to the power 2ⁿ − 2ᵏ − 1. Round zero acts first and b is fixed throughout.

**Theorem 1.1 (Conjecture 1 on the coefficient vectors).**

$$\forall Q \in \mathbb{F}_{2}[X],\; \operatorname{Irreducible}(Q) \land \operatorname{Even}(n) \implies \forall b \in \Gamma_{n},\; \operatorname{Bijective}(\sigma) \land \neg(\exists a \in \Gamma_{n},\; \forall c \in \Gamma_{n},\; \exists j \in \mathbb{N},\; \left(\sigma^{j}\right)\left(a\right) = c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/GravelPanarioThomsonEvenComposition.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Claude Gravel, Daniel Panario, David Thomson (2019). *Unicyclic strong permutations*. DOI: [10.1007/s12095-019-00384-4](https://doi.org/10.1007/s12095-019-00384-4). URL: <https://arxiv.org/abs/1809.03551v3>.

*Commentary.*

Here n is the natural degree of Q, Γₙ is the space of n binary coefficients, and σ is the composition for the given Q and b. The statement quantifies over every irreducible binary Q of even degree and every b, including zero. Irreducibility forces positive degree, and over the binary field it also forces monicity. The bijectivity clause makes the orbit assertion precisely the exclusion of a full cycle in Definition 1, P2.

The canonical power basis identifies coefficient vectors with the quotient field of cardinality 2ⁿ. Writing β for the image of b, each quotient round is Fᵏ ∘ J ∘ Tᵦ, where F is squaring, J is inversion extended by zero, and Tᵦ adds β. The round exponent is positive for every k < n, so the identity holds at x + β = 0 as well. Conjugation by the coefficient bijection gives the specified composition and preserves its orbits.

For n = 2h, applying the squaring relation of Remark 1 to adjacent rounds gives one factor of sign(F) per pair. Thus the composition has the sign of Fʰ. The map Fʰ is an involution and its nonzero fixed points are the kernel of the (2ʰ − 1)-st power map on the cyclic multiplicative group of order 2^(2h) − 1. Including zero gives 2ʰ fixed points. If h ≥ 2 the number of transpositions 2^(h − 1)(2ʰ − 1) is even, whereas a full cycle on 2ⁿ points is odd.

For n = 2 the exponents are 2 and 1. The composition x ↦ (x + β)² + β fixes β, which suffices to exclude a full cycle.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/GravelPanarioThomsonEvenComposition.result`
