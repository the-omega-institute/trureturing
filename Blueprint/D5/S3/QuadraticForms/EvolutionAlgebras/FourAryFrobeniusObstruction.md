# A four-ary obstruction to evolution embeddings

## Abstract

A symmetric four-linear algebra over the three-element field has no evolution embedding.

**Definition 1.1 (The unrestricted embedding claim).**

$$\operatorname{claim} = (\forall m \in \mathbb{N},\; 2 \le m \Rightarrow (\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] (2 : K) \ne 0 \Rightarrow (\forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] [\operatorname{FiniteDimensional}\left(K, V\right)] \forall mu \in \operatorname{Product}\left(K, m, V\right),\; (\forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(m\right)\right),\; \forall x \in \operatorname{Fin}\left(m\right) \to V,\; mu\left(x \circ sigma\right) = mu\left(x\right)) \Rightarrow (\exists E \in \operatorname{Type}_{1},\; \exists [\operatorname{AddCommGroup}\left(E\right)], \exists [\operatorname{Module}\left(K, E\right)], \exists nu \in \operatorname{Product}\left(K, m, E\right),\; (\forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(m\right)\right),\; \forall x \in \operatorname{Fin}\left(m\right) \to E,\; nu\left(x \circ sigma\right) = nu\left(x\right)) \land \left((\exists I \in \operatorname{Type}_{2},\; \exists b \in \operatorname{Basis}\left(I, K, E\right),\; \forall t \in \operatorname{Fin}\left(m\right) \to I,\; (\exists j \in \operatorname{Fin}\left(m\right),\; \exists k \in \operatorname{Fin}\left(m\right),\; t\left(j\right) \ne t\left(k\right)) \Rightarrow nu\left(b \circ t\right) = 0) \land (\exists f \in \operatorname{LinearMap}\left(K, V, E\right),\; \operatorname{Injective}\left(f\right) \land (\forall x \in \operatorname{Fin}\left(m\right) \to V,\; f\left(mu\left(x\right)\right) = nu\left(f \circ x\right)))\right)))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim` (`✓ std3`).

*Citation.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

Question 4.7 of Costoya, Fernández Ouaridi and Viruel asks whether every finite-dimensional commutative m-ary algebra embeds into an m-ary evolution algebra. The first interrogative of Survey Question 43 repeats this. Product(K, m, V) denotes a K-multilinear map from m copies of V to V. Commutativity means invariance under every permutation of the input slots. The target has a Hamel basis whose mixed basis tuples vanish, and the same-field linear embedding preserves every product. The displayed claim uses Type 1 for the target carrier and Type 2 for its Hamel basis index. The counterexample works at every independently chosen pair of target and basis-index universe levels.

**Theorem 1.2 (The characteristic-three counterexample).**

$$\neg (\forall m \in \mathbb{N},\; 2 \le m \Rightarrow (\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] (2 : K) \ne 0 \Rightarrow (\forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] [\operatorname{FiniteDimensional}\left(K, V\right)] \forall mu \in \operatorname{Product}\left(K, m, V\right),\; (\forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(m\right)\right),\; \forall x \in \operatorname{Fin}\left(m\right) \to V,\; mu\left(x \circ sigma\right) = mu\left(x\right)) \Rightarrow (\exists E \in \operatorname{Type}_{1},\; \exists [\operatorname{AddCommGroup}\left(E\right)], \exists [\operatorname{Module}\left(K, E\right)], \exists nu \in \operatorname{Product}\left(K, m, E\right),\; (\forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(m\right)\right),\; \forall x \in \operatorname{Fin}\left(m\right) \to E,\; nu\left(x \circ sigma\right) = nu\left(x\right)) \land \left((\exists I \in \operatorname{Type}_{2},\; \exists b \in \operatorname{Basis}\left(I, K, E\right),\; \forall t \in \operatorname{Fin}\left(m\right) \to I,\; (\exists j \in \operatorname{Fin}\left(m\right),\; \exists k \in \operatorname{Fin}\left(m\right),\; t\left(j\right) \ne t\left(k\right)) \Rightarrow nu\left(b \circ t\right) = 0) \land (\exists f \in \operatorname{LinearMap}\left(K, V, E\right),\; \operatorname{Injective}\left(f\right) \land (\forall x \in \operatorname{Fin}\left(m\right) \to V,\; f\left(mu\left(x\right)\right) = nu\left(f \circ x\right)))\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result` (`✓ std3`). ∎

*Resolves.* `Problems/costoya-fernandez-ouaridi-viruel-2026-m-ary-evolution-embedding` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"costoya-fernandez-ouaridi-viruel-2026-m-ary-evolution-embedding","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Take m = 4 and the source with coordinate vectors e₀ and e₁ over the three-element field. Sum the four terms that take coordinate 1 from exactly one slot and coordinate 0 from the other three, all with output along e₀. Permuting the slots permutes the summands. The product on (e₀, e₀, e₀, e₁) is e₀, and the product on (e₀, e₁, e₁, e₁) is zero.

Every natural-basis target over this field satisfies ν(x, x, x, y) = ν(x, y, y, y). Expand over the finite union of the Hamel coordinate supports of x and y. Mixed tuples vanish. At each remaining index, the coefficients agree by a³b = ab³, since cubing fixes each scalar. This is the Frobenius exchange condition at q = 3 and t = 4 in Hugues Randriambololona, On products and powers of linear codes under componentwise multiplication, Appendix A, §A.5 (https://arxiv.org/html/1312.0022v3#Ax1.entry5). Multiplicativity would send the unequal source values to the same target value, contradicting injectivity.

The narrower expectation for characteristic zero or characteristic p > m remains outside this result, as does the second interrogative of Survey Question 43 on graphs, automorphism group schemes and universality.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.result`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution](MultilinearEvolution.md)
