# Sharp ternary evolution envelopes in characteristic two

## Abstract

Every perfect alternating ternary product over a field of characteristic two has evolution embedding dimension six.

**Theorem 1.1 (The minimum dimension is six).**

$$\forall K \in FieldOfCharacteristicTwo,\; \forall A \in \operatorname{Module}\left(K\right),\; \forall mu \in \operatorname{LinearMap}\left(K, A, \operatorname{LinearMap}\left(K, A, A\right)\right),\; (\operatorname{finrank}\left(K, A\right) = 3 \land \left(\operatorname{Commutative}\left(mu\right) \land \left(\operatorname{Alternating}\left(mu\right) \land \operatorname{Perfect}\left(mu\right)\right)\right)) \Rightarrow \operatorname{MinimumEvolutionDimensionIsSix}\left(mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.minimum_evolution_dimension_eq_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

Let K be any field of characteristic two and let A be three-dimensional over K. The product mu is commutative and bilinear, every element squares to zero, and the linear span of all pair products is A. Here perfect describes the product span. The field may be imperfect. MinimumEvolutionDimensionIsSix gives an injective multiplicative linear map into a six-dimensional evolution algebra whose whole product span lies in the image. It also bounds the dimension of every finite-dimensional evolution target of an injective multiplicative linear map from below by six, even without the product-span condition.

In any source basis B the three mixed products span A by bilinearity, commutativity and vanishing basis squares. In Definition 3.3 of Costoya, Fernández Ouaridi and Viruel, the output vectors of each epsilon_B representation must therefore span A, so at least three are necessary. Their unordered-pair construction in Remark 3.4 gives the matching upper bound. Thus epsilon_B is three for every B and Corollary 3.6 gives evolution embedding dimension six.

Lean formalizes this consequence with an independent Frobenius proof. In any natural basis of the target let S send the i-th coordinate vector to the square of the i-th basis vector. The product is S applied to the pointwise coordinate product. The embedding matrix has a left inverse. Entrywise Frobenius preserves that matrix identity, so the three squared columns are independent and lie in the kernel of S by alternation. Perfection places the entire three-dimensional image of the embedding in the range of S. Rank-nullity gives the lower bound.

For attainment, use the basis construction of Costoya, Fernández Ouaridi and Viruel in the proof of Theorem 3.5. Send coordinates (x0,x1,x2) to (x0,x1,x2,x0+x1,x0+x2,x1+x2). The last three basis squares are the images of the mixed products for the pairs 01, 02 and 12. Each of the first three basis squares is the image of its source square minus the two incident mixed products. The six coordinate vectors form a natural basis and all target products lie in the image.

**Theorem 1.2 (An explicit witness for Question 3.7).**

$$\forall K \in FieldOfCharacteristicTwo,\; \operatorname{finrank}\left(K, \operatorname{Triple}\left(K\right)\right) = 3 \land \left(\operatorname{Commutative}\left(\operatorname{ternaryProduct}\left(K\right)\right) \land \left(\operatorname{Alternating}\left(\operatorname{ternaryProduct}\left(K\right)\right) \land \left(\operatorname{Perfect}\left(\operatorname{ternaryProduct}\left(K\right)\right) \land \left((\operatorname{ternaryProduct}\left(K\right)\left(\operatorname{e}\left(0\right), \operatorname{e}\left(1\right)\right) = \operatorname{e}\left(0\right) \land \left(\operatorname{ternaryProduct}\left(K\right)\left(\operatorname{e}\left(0\right), \operatorname{e}\left(2\right)\right) = \operatorname{e}\left(1\right) \land \operatorname{ternaryProduct}\left(K\right)\left(\operatorname{e}\left(1\right), \operatorname{e}\left(2\right)\right) = \operatorname{e}\left(2\right)\right)) \land \operatorname{MinimumEvolutionDimensionIsSix}\left(\operatorname{ternaryProduct}\left(K\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.ternary_product_attains_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

On K cubed take the coordinate basis (e0,e1,e2) and define the mixed products e0 e1 = e0, e0 e2 = e1, and e1 e2 = e2, with zero basis squares. Commutativity extends the products to both orders. In characteristic two all element squares vanish, and the mixed products span K cubed. The minimum is six, which gives n(n+1)/2 at n = 3 for each field of characteristic two. This formalizes a prior consequence of the published formula for Question 3.7 and Survey Question 42 in dimension three and characteristic two. The corresponding dossier is Problems/costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-char-two.md. Over the binary field the separate field-multiplication witness on F8 follows from the published symmetric bilinear rank of finite-field multiplication.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.minimum_evolution_dimension_eq_six`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoTernaryEnvelope.ternary_product_attains_six`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)
