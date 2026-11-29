# Symmetric multilinear algorithms and evolution embeddings

## Abstract

Finite algorithms characterize evolution embeddings of finite-dimensional multilinear products.

Let K be a field in Lean universe u, m an arity, and V a K-vector space. Product(K, m, V) denotes a multilinear map with m copies of V as inputs and output in V. A natural Hamel basis annihilates each basis tuple using distinct indices in two slots. PreservesProduct means applying f to the source product gives the target product of the mapped tuple.

**Definition 1.1 (Symmetry in the slots).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.IsSymmetric`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.IsSymmetric` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Precomposing the input tuple with any permutation of Fin m leaves the value of the multilinear map unchanged. The output space can differ from the input space.

**Definition 1.2 (Finite symmetric multilinear algorithms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.HasAlgorithm`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.HasAlgorithm` (`✓ std3`).

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Use a finite family of linear forms on the source and one vector weight in the codomain for each form. On each input tuple, evaluate the form on all slots, multiply the scalars, scale its weight by that product and sum over the forms.

**Definition 1.3 (A slot decomposition).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.exchangeTuple`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.exchangeTuple` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

An equivalence from Fin m to Fin q ⊕ (Unit ⊕ Fin r) places q copies of u in the first block, v in the singleton, and the inputs z in the remaining slots.

**Definition 1.4 (Frobenius exchange).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.FrobeniusExchange`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.FrobeniusExchange` (`✓ std3`).

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

For every such decomposition and inputs u, v, z, swapping u and v preserves the value. At the field cardinality q this gives Appendix A.5 for symmetric maps. The condition is vacuous for m ≤ q.

**Theorem 1.5 (Mapping an exchange tuple).**

$$\operatorname{compose}\left(b, \operatorname{exchangeTuple}\left(e, u, v, z\right)\right) = \operatorname{exchangeTuple}\left(e, \operatorname{value}\left(b, u\right), \operatorname{value}\left(b, v\right), \operatorname{compose}\left(b, z\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.comp_exchangeTuple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each slot, its image under the splitting equivalence determines whether to use the map of the repeated value, of the singleton value or of the selected tail entry.

**Theorem 1.6 (Recovering an algorithm from a Hamel embedding).**

$$\forall E \in \operatorname{Type}_{e},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall I \in \operatorname{Type}_{i},\; \forall nu \in \operatorname{Product}\left(K, m, E\right),\; \forall b \in \operatorname{Basis}\left(I, K, E\right),\; \forall f \in \operatorname{LinearMap}\left(K, V, E\right),\; \left(\operatorname{IsNaturalBasis}\left(nu, b\right) \land \left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right) \Rightarrow \operatorname{HasAlgorithm}\left(mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_of_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume m ≥ 2 and V finite-dimensional. Take the union of the supports of the images of a source basis. All embedded inputs have coordinates in that finite set. Multilinear expansion retains only constant basis tuples, and a linear left inverse sends the surviving target weights back to V. The carrier E and index I have independent universes and may have arbitrary dimension and cardinality.

**Theorem 1.7 (Finite coordinate target of an algorithm).**

$$\left(\forall x \in \operatorname{Fin}\left(m\right) \to V,\; mu\left(x\right) = \sum_{j \in \operatorname{Fin}\left(r\right)} (\prod_{k \in \operatorname{Fin}\left(m\right)} \left(ell_{j}\right)\left(x\left(k\right)\right)) \cdot w_{j}\right) \Rightarrow \left(\exists nu \in \operatorname{Product}\left(K, m, J \to K\right),\; \exists f \in \operatorname{LinearMap}\left(K, V, J \to K\right),\; \operatorname{IsSymmetric}\left(nu\right) \land \left(\operatorname{IsNaturalBasis}\left(nu, \operatorname{basisFun}\left(K, J\right)\right) \land \left(\left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right) \land \left(\operatorname{span}\left(K, \operatorname{range}\left(nu\right)\right) \le \operatorname{range}\left(f\right) \land \left(\left(\forall x \in V,\; \forall j \in \operatorname{Fin}\left(r\right),\; \operatorname{value}\left(f, x, \operatorname{inl}\left(j\right)\right) = \operatorname{value}\left(ell, j, x\right)\right) \land \left(\left(\forall x \in V,\; \forall j \in \operatorname{Fin}\left(\operatorname{finrank}\left(K, V\right)\right),\; \operatorname{value}\left(f, x, \operatorname{inr}\left(j\right)\right) = \operatorname{coord}\left(j, x\right)\right) \land \left(\forall j \in \operatorname{Fin}\left(\operatorname{finrank}\left(K, V\right)\right),\; \operatorname{diagonal}\left(nu, \operatorname{inr}\left(j\right)\right) = 0\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_envelope_of_algorithm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume m ≥ 2 and V finite-dimensional. Supply linear forms ℓ indexed by Fin r and weights w in V satisfying the displayed expansion. Take J to be the disjoint sum of Fin r and Fin (finrank K V). In the formula, coord denotes the source basis coordinates, basisFun is the standard basis, diagonal evaluates ν on its constant basis tuple, and value is function application. The first coordinates are the algorithm forms. The remaining coordinates come from the dual basis and force injectivity. Their diagonal products are zero. Each of the first r diagonal products is the image of its algorithm weight, so every target product lies in the image.

**Theorem 1.8 (Equivalence for finite-dimensional sources).**

$$\operatorname{HasAlgorithm}\left(mu\right) \Leftrightarrow \left(\exists E \in \operatorname{Type}_{\operatorname{max}\left(u, e\right)},\; \exists [\operatorname{AddCommGroup}\left(E\right)], \exists [\operatorname{Module}\left(K, E\right)], \exists nu \in \operatorname{Product}\left(K, m, E\right),\; \operatorname{IsSymmetric}\left(nu\right) \land \left(\left(\exists I \in \operatorname{Type}_{i},\; \exists b \in \operatorname{Basis}\left(I, K, E\right),\; \operatorname{IsNaturalBasis}\left(nu, b\right)\right) \land \left(\exists f \in \operatorname{LinearMap}\left(K, V, E\right),\; \operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_iff_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume m ≥ 2 and V finite-dimensional. The finite coordinate target can be lifted to the stated carrier universe and its basis can be reindexed independently. The reverse direction uses the finite union of supports at the given carrier and index levels.

**Theorem 1.9 (Frobenius exchange for algorithms).**

$$\operatorname{HasAlgorithm}\left(mu\right) \Rightarrow \operatorname{FrobeniusExchange}\left(q, mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Here q is the finite field size. In each algorithm summand the scalar factors agree by a^q = a and b^q = b. The statement applies to arbitrary source and output modules over K in every arity.

**Theorem 1.10 (Frobenius exchange for Hamel embeddings).**

$$\left(\operatorname{IsNaturalBasis}\left(nu, b\right) \land \left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right) \Rightarrow \operatorname{FrobeniusExchange}\left(q, mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange_of_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a field of size q, expand the two input tuples over the union of their finite coordinate supports. The two coefficients at each basis index agree by the scalar identity. Multiplicativity and injectivity transfer exchange to the source. This argument permits an infinite-dimensional source and independent target carrier and basis-index universes, in every arity.

**Theorem 1.11 (A counterexample above the field size).**

$$\operatorname{finrank}\left(K, \operatorname{Fin}\left(2\right) \to K\right) = 2 \land \left(\operatorname{IsSymmetric}\left(\operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\neg \operatorname{FrobeniusExchange}\left(q, \operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\neg \operatorname{HasAlgorithm}\left(\operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\forall E \in \operatorname{Type}_{e},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall I \in \operatorname{Type}_{i},\; \forall nu \in \operatorname{Product}\left(K, m, E\right),\; \forall b \in \operatorname{Basis}\left(I, K, E\right),\; \operatorname{IsNaturalBasis}\left(nu, b\right) \Rightarrow \left(\forall f \in \operatorname{LinearMap}\left(K, \operatorname{Fin}\left(2\right) \to K, E\right),\; \operatorname{Injective}\left(f\right) \Rightarrow \neg \operatorname{PreservesProduct}\left(\operatorname{oneSecondProduct}\left(m\right), nu, f\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_field_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q be the size of K and m > q. Sum the monomials taking the second coordinate in one slot and the first coordinate in all others, with output along the first basis vector. Permutations reindex the summands. With u the first basis vector, v the second and all remaining inputs equal to u, the exchange tuples evaluate to u and zero. The second tuple has q copies of v, and every field has q ≥ 2. The two necessity results exclude algorithms and embeddings. At q = 2 the first excluded arity is three.

SymmetricMultilinearAlgorithm proves the interpolation results that give the positive embedding direction and the exact classification. The broad refutation is recorded in FourAryFrobeniusObstruction.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.FrobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.HasAlgorithm`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.IsSymmetric`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.comp_exchangeTuple`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.exchangeTuple`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_envelope_of_algorithm`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_field_obstruction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange_of_embedding`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_iff_embedding`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_of_embedding`
