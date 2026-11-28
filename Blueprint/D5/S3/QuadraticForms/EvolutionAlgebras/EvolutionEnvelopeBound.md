# An improved evolution-envelope bound

## Abstract

Every commutative algebra of dimension n at least five over any field has an evolution envelope of dimension at most n(n+1)/2 minus one.

**Theorem 1.1 (One dimension below the triangular bound).**

$$\forall K \in \operatorname{Type}_{u},\; [\operatorname{Field}\left(K\right)] \forall A \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(K, A\right)] [\operatorname{FiniteDimensional}\left(K, A\right)] \forall \mu : \operatorname{LinearMap}\left(K, A, \operatorname{LinearMap}\left(K, A, A\right)\right), (\forall x \in A,\; \forall y \in A,\; \mu\left(x, y\right) = \mu\left(y, x\right)) \Rightarrow \left(\forall n \in \mathbb{N},\; (\operatorname{finrank}\left(K, A\right) = n) \Rightarrow \left((5 \le n) \Rightarrow \left(\exists I \in \operatorname{Type},\; [\operatorname{Fintype}\left(I\right)] \operatorname{let} E := I \to K, \exists \nu : \operatorname{LinearMap}\left(K, E, \operatorname{LinearMap}\left(K, E, E\right)\right), \exists f \in \operatorname{LinearMap}\left(K, A, E\right),\; \operatorname{IsEvolutionAlgebra}\left(\nu\right) \land \left(\operatorname{Injective}\left(f\right) \land \left((\forall x \in A,\; \forall y \in A,\; f\left(\mu\left(x, y\right)\right) = \nu\left(f\left(x\right), f\left(y\right)\right)) \land \left(\operatorname{square}\left(\nu\right) \le \operatorname{range}\left(f\right) \land \operatorname{finrank}\left(K, E\right) \le \frac{n(n+1)}{2}-1\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result` (`✓ std3`). ∎

*Resolves.* `Problems/cfv-2026-evolution-envelope-attainment` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cfv-2026-evolution-envelope-attainment","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Let K be any field and let A be an n-dimensional K-vector space with any commutative bilinear product. The formula quantifies over the field and vector-space universes independently. It gives a finite coordinate space E with a bilinear product, an actual natural basis whose distinct basis vectors have zero product, and an injective linear map f preserving products. The span of all products in E lies in the range of f, so this range is an ideal.

Costoya, Fernández Ouaridi and Viruel construct envelopes from off-diagonal expansions in Theorem 3.5. Their formula for the minimum in Corollary 3.6 optimizes over bases. Split A into spaces of dimensions 2 and n minus 2. The map taking a pair from the second space to the sum of its cross products with the two basis vectors of the first has a nonzero kernel because 2(n minus 2) exceeds n.

A dependent kernel pair gives a zero product of two vectors that can be included in a basis, saving one pair term. An independent kernel pair gives two disjoint pairs with opposite products in an adapted basis. One linear form with values 1, 1, 1, and minus 1 on the four vectors represents both products. Subtract its contribution from the remaining pair values and use the ordinary pair terms for that residual. The n original coordinates supply the diagonal entries after the form contributions are removed. The construction works in characteristic two as well.

For every field and every dimension n at least five, the minimum evolution-envelope dimension is strictly below n(n+1)/2. This gives the negative answer in that range to Question 3.7 and to the attainment sentence of survey Question 42.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)
