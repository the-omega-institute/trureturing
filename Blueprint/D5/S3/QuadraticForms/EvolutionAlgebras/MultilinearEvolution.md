# Symmetric multilinear algorithms and evolution embeddings

## Abstract

Finite algorithms characterize evolution embeddings of finite-dimensional multilinear products.

Let K be a field in Lean universe u, m ≥ 2 an arity, and V a K-vector space. Product(K, m, V) denotes a multilinear map with m copies of V as inputs and output in V. A natural Hamel basis annihilates each basis tuple using distinct indices in two slots. PreservesProduct means applying f to the source product gives the target product of the mapped tuple.

An algorithm expresses μ on every tuple x as a sum over finitely many j of the weight wⱼ scaled by the product over slots k of ℓⱼ(xₖ), with each ℓⱼ a K-linear form on V. For a finite field of size q, FrobeniusExchange requires equality on tuples formed by placing q copies of u, one copy of v and n remaining inputs in any split of the m slots, then swapping u and v. For symmetric products this is the identity in Appendix A.5. The condition is vacuous for m ≤ q. Appendix A.7 gives the equivalence with algorithms for finite-dimensional symmetric maps over finite fields. (https://arxiv.org/html/1312.0022v3#Ax1.entry5, https://arxiv.org/html/1312.0022v3#Ax1.entry7)

**Theorem 1.1 (Recovering an algorithm from a Hamel embedding).**

$$\forall E \in \operatorname{Type}_{e},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall I \in \operatorname{Type}_{i},\; \forall nu \in \operatorname{Product}\left(K, m, E\right),\; \forall b \in \operatorname{Basis}\left(I, K, E\right),\; \forall f \in \operatorname{LinearMap}\left(K, V, E\right),\; \left(\operatorname{IsNaturalBasis}\left(nu, b\right) \land \left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right) \Rightarrow \operatorname{HasAlgorithm}\left(mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_of_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite-dimensional V, take the union of the supports of the images of a source basis. All embedded inputs have coordinates in that finite set. Multilinear expansion retains only constant basis tuples, and a linear left inverse sends the surviving target weights back to V. The carrier E and index I have independent universes and may have arbitrary dimension and cardinality.

**Theorem 1.2 (Finite coordinate target of an algorithm).**

$$\exists nu \in \operatorname{Product}\left(K, m, J \to K\right),\; \exists f \in \operatorname{LinearMap}\left(K, V, J \to K\right),\; \operatorname{IsSymmetric}\left(nu\right) \land \left(\operatorname{IsNaturalBasis}\left(nu, \operatorname{basisFun}\left(K, J\right)\right) \land \left(\left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right) \land \left(\operatorname{span}\left(K, \operatorname{range}\left(nu\right)\right) \le \operatorname{range}\left(f\right) \land \left(\left(\forall x \in V,\; \forall j \in \operatorname{Fin}\left(r\right),\; \operatorname{value}\left(f, x, \operatorname{inl}\left(j\right)\right) = \operatorname{value}\left(ell, j, x\right)\right) \land \left(\left(\forall x \in V,\; \forall j \in \operatorname{Fin}\left(\operatorname{finrank}\left(K, V\right)\right),\; \operatorname{value}\left(f, x, \operatorname{inr}\left(j\right)\right) = \operatorname{coord}\left(j, x\right)\right) \land \left(\forall j \in \operatorname{Fin}\left(\operatorname{finrank}\left(K, V\right)\right),\; \operatorname{diagonal}\left(nu, \operatorname{inr}\left(j\right)\right) = 0\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_envelope_of_algorithm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given an algorithm of length r on finite-dimensional V take J to be the disjoint sum of Fin r and Fin (finrank K V). In the formula, coord denotes the source basis coordinates, basisFun is the standard basis, diagonal evaluates ν on its constant basis tuple, and value is function application. The first coordinates are the algorithm forms. The remaining coordinates come from the dual basis and force injectivity. Their diagonal products are zero. Each of the first r diagonal products is the image of its algorithm weight, so every target product lies in the image.

**Theorem 1.3 (Equivalence for finite-dimensional sources).**

$$\operatorname{HasAlgorithm}\left(mu\right) \Leftrightarrow \left(\exists E \in \operatorname{Type}_{\operatorname{max}\left(u, e\right)},\; \exists [\operatorname{AddCommGroup}\left(E\right)], \exists [\operatorname{Module}\left(K, E\right)], \exists nu \in \operatorname{Product}\left(K, m, E\right),\; \operatorname{IsSymmetric}\left(nu\right) \land \left(\left(\exists I \in \operatorname{Type}_{i},\; \exists b \in \operatorname{Basis}\left(I, K, E\right),\; \operatorname{IsNaturalBasis}\left(nu, b\right)\right) \land \left(\exists f \in \operatorname{LinearMap}\left(K, V, E\right),\; \operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_iff_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite coordinate target can be lifted to the stated carrier universe and its basis can be reindexed independently. The reverse direction uses the finite union of supports at the given carrier and index levels.

**Theorem 1.4 (Frobenius exchange for algorithms).**

$$\operatorname{HasAlgorithm}\left(mu\right) \Rightarrow \operatorname{FrobeniusExchange}\left(q, mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here q is the finite field size and the statement permits arbitrary source and output modules over K, in every arity. In each summand the two scalars satisfy a^q b = a b^q, using a^q = a and b^q = b.

**Theorem 1.5 (Frobenius exchange for Hamel embeddings).**

$$\left(\operatorname{IsNaturalBasis}\left(nu, b\right) \land \left(\operatorname{Injective}\left(f\right) \land \operatorname{PreservesProduct}\left(mu, nu, f\right)\right)\right) \Rightarrow \operatorname{FrobeniusExchange}\left(q, mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange_of_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a field of size q, expand the two input tuples over the union of their finite coordinate supports. The two coefficients at each basis index agree by the scalar identity. Multiplicativity and injectivity transfer exchange to the source. This argument permits an infinite-dimensional source and independent target carrier and basis-index universes, in every arity.

**Theorem 1.6 (A counterexample above the field size).**

$$\operatorname{finrank}\left(K, \operatorname{Fin}\left(2\right) \to K\right) = 2 \land \left(\operatorname{IsSymmetric}\left(\operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\neg \operatorname{FrobeniusExchange}\left(q, \operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\neg \operatorname{HasAlgorithm}\left(\operatorname{oneSecondProduct}\left(m\right)\right) \land \left(\forall E \in \operatorname{Type}_{e},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall I \in \operatorname{Type}_{i},\; \forall nu \in \operatorname{Product}\left(K, m, E\right),\; \forall b \in \operatorname{Basis}\left(I, K, E\right),\; \operatorname{IsNaturalBasis}\left(nu, b\right) \Rightarrow \left(\forall f \in \operatorname{LinearMap}\left(K, \operatorname{Fin}\left(2\right) \to K, E\right),\; \operatorname{Injective}\left(f\right) \Rightarrow \neg \operatorname{PreservesProduct}\left(\operatorname{oneSecondProduct}\left(m\right), nu, f\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_field_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q be the size of K and m > q. Sum the monomials taking the second coordinate in one slot and the first coordinate in all others, with output along the first basis vector. Permutations reindex the summands. With u the first basis vector, v the second and all remaining inputs equal to u, the exchange tuples evaluate to u and zero. The second tuple has q copies of v, and every field has q ≥ 2. The two necessity results exclude algorithms and embeddings. At q = 2 the first excluded arity is three.

The formal positive direction still requires algorithm existence over infinite fields and the sufficiency of Frobenius exchange over finite fields. The transfer applies once an evaluation-span proof supplies the algorithm. The broad refutation is recorded in FourAryFrobeniusObstruction.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_envelope_of_algorithm`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.finite_field_obstruction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.frobeniusExchange_of_embedding`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_iff_embedding`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.hasAlgorithm_of_embedding`
