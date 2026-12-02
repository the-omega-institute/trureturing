# Perfect evolution algebras from odd-degree extensions in characteristic two

## Abstract

In characteristic two, an extension of odd degree d greater than one has a perfect evolution product on its trace kernel. Its square agrees with the field square, and zero is the only vector whose square equals a given base-field scalar multiple of itself.

**Theorem 1.1 (The characteristic-two case of Conjecture 1).**

$$\forall K \in \operatorname{Type},\; \forall L \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] [\operatorname{Field}\left(L\right)] [\operatorname{Algebra}\left(K, L\right)] [\operatorname{CharP}\left(K, 2\right)] (\operatorname{Odd}\left(\operatorname{finrank}\left(K, L\right)\right) \land 1 < \operatorname{finrank}\left(K, L\right)) \Rightarrow (\operatorname{finrank}\left(K, \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right)\right) = \operatorname{finrank}\left(K, L\right) - 1 \land \left(0 < \operatorname{finrank}\left(K, \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right)\right) \land (\exists mu \in \operatorname{LinearMap}\left(K, \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right), \operatorname{LinearMap}\left(K, \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right), \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right)\right)\right),\; \operatorname{IsEvolutionAlgebra}\left(mu\right) \land \left(\operatorname{square}\left(mu\right) = \operatorname{top} \land \left((\forall x \in \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right),\; \operatorname{val}\left(mu\left(x, x\right)\right) = \operatorname{val}\left(x\right)^{2}) \land (\forall a \in K,\; \forall x \in \operatorname{ker}\left(\operatorname{trace}\left(K, L\right)\right),\; mu\left(x, x\right) = a \cdot x \Leftrightarrow x = 0)\right)\right))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.exists_perfect_evolution_algebra` (`✓ std3`). ∎

*Resolves.* `Problems/kaygorodov-martin-gonzalez-viruel-2026-char-two-odd-extensions` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.exists_perfect_evolution_algebra`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kaygorodov-martin-gonzalez-viruel-2026-char-two-odd-extensions","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.exists_perfect_evolution_algebra","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Yuri Lyubich; Alexander Tsukerman (2014). *Idempotents in nonassociative algebras and eigenvectors of quadratic operators*. DOI: [10.48550/arXiv.1403.4623](https://doi.org/10.48550/arXiv.1403.4623). URL: <https://arxiv.org/abs/1403.4623v1>.

*Commentary.*

Let K have characteristic two and let L be an extension with odd finrank d greater than one. Positive finrank gives finite dimensionality. The inseparable degree is a power of two dividing d, so it is one and the extension is separable. The trace takes 1 to 1, so its kernel has dimension d minus one, which is positive. The product is a K-linear map into K-linear endomorphisms of this kernel. IsEvolutionAlgebra asserts commutativity and the existence of a basis with zero mixed products. The square is the span of all pair products, and top denotes the whole kernel. The notation val includes a trace-kernel element into L, and the dot denotes scalar multiplication.

Lyubich and Tsukerman construct an idempotent-free quotient by the ground field in section 3, equations (3.1) and (3.2). With the trace projection, the quotient is identified with the trace kernel. Trace commutes with squaring in characteristic two, so the quotient square at a trace-zero representative is its field square.

Choose a basis of the trace kernel and define a bilinear product by setting all mixed basis products to zero and each basis square equal to its field square. In characteristic two, squaring any linear combination under this product agrees with field squaring. Separability gives linear independence of the basis squares over K by the Mathlib theorem LinearIndependent.map_pow_expChar_pow_of_isSeparable. There are as many basis squares as the dimension of the trace kernel, so they span it and the product is perfect.

If the square of a nonzero trace-zero element equals a scalar multiple of itself, cancellation in L identifies the element with that scalar in L. Its trace is the scalar, since the trace of 1 is 1. The scalar must therefore be zero. Taking the scalar to be 1 gives the zero-only idempotent assertion.

Kaygorodov, Martín González and Viruel give the cubic case in Theorem 18(2). This proves the characteristic-two case of their Conjecture 1 for every odd extension degree greater than one, with the dimension fixed by the given extension.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.exists_perfect_evolution_algebra`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)
