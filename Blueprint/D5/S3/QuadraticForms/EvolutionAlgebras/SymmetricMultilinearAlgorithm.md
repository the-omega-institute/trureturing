# Exact criteria for multilinear evolution embeddings

## Abstract

Evaluation spans give the exact field-size threshold and individual Frobenius criterion for evolution embeddings.

The source V and codomain W are vector spaces over K in independent universes. Only the source is assumed finite-dimensional in the existence theorems. MultilinearEvolution defines the shared symmetry, algorithm and exchange predicates and proves that every algorithm satisfies exchange over a finite field.

**Theorem 1.1 (One slot decomposition suffices).**

$$\operatorname{FrobeniusExchange}\left(q, \mu\right) \Leftrightarrow \left(\forall u \in V,\; \forall v \in V,\; \forall z \in \operatorname{Fin}\left(r\right) \to V,\; \mu\left(\operatorname{exchangeTuple}\left(e, u, v, z\right)\right) = \mu\left(\operatorname{exchangeTuple}\left(e, v, u, z\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange_iff_on_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Fix e from Fin m to Fin q ⊕ (Unit ⊕ Fin r) and assume IsSymmetric μ. All decompositions have the same residual arity by cardinality of the finite slots. Composing their equivalences gives a slot permutation. Symmetry transports the identity from the chosen decomposition to each other one. The forward direction specializes the definition.

**Theorem 1.2 (Every symmetric map over an infinite field has an algorithm).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Let K be infinite. Choose a finite basis for V and index the data by the multiplicities of basis tuples. Symmetry gives a well-defined vector value for each multiplicity function. A linear form annihilating the scalar evaluation vectors would give a homogeneous polynomial that vanishes everywhere. Mathlib's homogeneous vanishing theorem forces each coefficient to be zero, so the evaluation vectors span.

A finite spanning family expresses each coordinate vector. Combining those scalar coefficients with the vector data produces weights in W. The resulting algorithm and the original map agree on all basis tuples, so Module.Basis.ext_multilinear proves equality. This works in every characteristic, including characteristic two.

**Theorem 1.3 (The homogeneous evaluation bound includes the field size).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(m \le q \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_le_card` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Assume finite-dimensional V and let q be the cardinality of K. The same homogeneous vanishing theorem applies to total degree m ≤ q over a finite field of size q. Homogeneity gives the endpoint m = q. The algorithm still has arbitrary vector weights in W.

**Theorem 1.4 (Exchange suffices in every finite-field arity).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{FrobeniusExchange}\left(q, \mu\right) \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_frobenius_exchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Assume finite-dimensional V and let q be the cardinality of K. Preserve exponent zero and replace each positive exponent a by 1 + ((a − 1) mod (q − 1)). Evaluation is unchanged and every reduced exponent is less than q. Mathlib's bounded-degree evaluation theorem gives linear independence of the distinct reduced monomials as functions.

Two equal reductions of fixed total degree have the same support and the same total number of blocks of q − 1 remaining above the residues. Moving a block between two supported coordinates preserves the basis value by exchange. These moves connect the two block allocations. This proves the fixed-degree relation used from Appendix A.8, which credits the homogeneous projective vanishing ideal to Mercier and Rolland. The scalar evaluation vectors then interpolate the well-defined vector data on the reduced exponents.

**Theorem 1.5 (The finite-field algorithm criterion).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{HasAlgorithm}\left(\mu\right) \Leftrightarrow \operatorname{FrobeniusExchange}\left(q, \mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_iff_frobenius_exchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

With q the cardinality of K, the two directions give Appendix A.7 for every symmetric multilinear map from a finite-dimensional source, in every arity. Interpolation handles an arbitrary codomain directly and needs no choice of a codomain basis. The criterion applies to individual maps above the field-size bound.

**Definition 1.6 (The finite coordinate envelope).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasFiniteEvolutionEnvelope`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasFiniteEvolutionEnvelope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For some r, the target carrier is the space of K-valued coordinates on Fin r ⊕ Fin (finrank K V). Its symmetric product is natural for the standard basis and the injective linear map preserves the source product. The span of all target products lies in the image. The final coordinates are the dual coordinates of the chosen source basis and have zero diagonal products.

**Theorem 1.7 (Finite evolution envelopes over infinite fields).**

$$2 \le m \Rightarrow \left(\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \operatorname{HasFiniteEvolutionEnvelope}\left(\mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_of_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Let K be infinite and V finite-dimensional. Interpolate a symmetric algorithm and apply the finite coordinate construction, which puts every target product in the image.

**Theorem 1.8 (Finite evolution envelopes through the field size).**

$$2 \le m \Rightarrow \left(\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(m \le q \Rightarrow \operatorname{HasFiniteEvolutionEnvelope}\left(\mu\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_of_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

For finite K of size q and finite-dimensional V, homogeneous interpolation gives a finite algorithm through arity q, including equality. The same coordinate construction supplies the envelope.

**Theorem 1.9 (The finite-envelope criterion).**

$$2 \le m \Rightarrow \left(\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{HasFiniteEvolutionEnvelope}\left(\mu\right) \Leftrightarrow \operatorname{FrobeniusExchange}\left(q, \mu\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_iff_frobeniusExchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

For finite K of size q and finite-dimensional V, a natural-basis embedding forces exchange. Conversely exchange gives an algorithm by reduced-exponent interpolation, and the finite coordinate construction turns that algorithm into an envelope.

**Theorem 1.10 (The arbitrary Hamel embedding criterion).**

$$2 \le m \Rightarrow \left(\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{HamelEvolutionEmbedding}\left(\mu\right) \Leftrightarrow \operatorname{FrobeniusExchange}\left(q, \mu\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.evolutionEmbedding_iff_frobeniusExchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

For finite K of size q and finite-dimensional V, HamelEvolutionEmbedding denotes the existence of a symmetric product on a target of universe max u e with a natural Hamel basis indexed in universe i and an injective linear product-preserving map. The finite-support transfer and the algorithm criterion give the equivalence. The target need not be finite-dimensional.

**Theorem 1.11 (Exact uniform threshold over finite fields).**

$$2 \le m \Rightarrow \left(\operatorname{AllSymmetricProductsHaveFiniteEnvelopes}\left(K, m\right) \Leftrightarrow m \le q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.all_symmetric_products_embed_iff_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Let K have size q. The left side quantifies over every finite-dimensional source in K's universe and every symmetric arity-m product on it. The positive result for individual sources allows any universe. For m > q the symmetric coordinate-plane product violates exchange and excludes even arbitrary Hamel targets. This includes arity three over the field of size two.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasFiniteEvolutionEnvelope`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.all_symmetric_products_embed_iff_le_card`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.evolutionEmbedding_iff_frobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange_iff_on_split`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_iff_frobenius_exchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_frobenius_exchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_infinite`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_le_card`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_iff_frobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_of_infinite`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasFiniteEvolutionEnvelope_of_le_card`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution](MultilinearEvolution.md)
