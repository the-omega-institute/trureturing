# Evaluation spans for symmetric multilinear algorithms

## Abstract

Evaluation spans give finite symmetric multilinear algorithms over infinite fields and an exact criterion over finite fields.

**Definition 1.1 (A multilinear operation with a common source).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.Product`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.Product` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a field K and K-vector spaces V and W, Product K V W m is a K-multilinear map from m copies of V into W. The spaces may live in independent universes. The existence theorems assume finite dimension only for V.

**Definition 1.2 (Symmetry in the slots).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.IsSymmetric`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.IsSymmetric` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

IsSymmetric μ says that precomposing the input tuple with any permutation of Fin m leaves its value under μ unchanged.

**Definition 1.3 (Finite symmetric multilinear algorithms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasAlgorithm`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasAlgorithm` (`✓ std3`).

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

HasAlgorithm μ asserts a finite family of linear forms on V and a vector weight in W for each form. For every input tuple, evaluate each form on all slots, multiply the scalars, multiply that term's weight by the resulting scalar, and sum the vectors. The same forms and weights serve every tuple.

**Definition 1.4 (A slot decomposition).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.exchangeTuple`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.exchangeTuple` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Given an equivalence from Fin m to Fin q ⊕ (Unit ⊕ Fin r), the first block receives q copies of u, the singleton receives v, and the last block receives the tuple z.

**Definition 1.5 (Frobenius exchange).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.FrobeniusExchange`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.FrobeniusExchange` (`✓ std3`).

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

For every such slot decomposition and inputs u, v, z, exchanging u and v across the repeated and singleton blocks gives the same value. With q equal to the field size, this is Appendix A.5 for symmetric maps. When m ≤ q there is no slot decomposition and the condition holds vacuously.

**Theorem 1.6 (One slot decomposition suffices).**

$$\operatorname{FrobeniusExchange}\left(q, \mu\right) \Leftrightarrow \left(\forall u \in V,\; \forall v \in V,\; \forall z \in \operatorname{Fin}\left(r\right) \to V,\; \mu\left(\operatorname{exchangeTuple}\left(e, u, v, z\right)\right) = \mu\left(\operatorname{exchangeTuple}\left(e, v, u, z\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange_iff_on_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Fix e from Fin m to Fin q ⊕ (Unit ⊕ Fin r) and assume IsSymmetric μ. All decompositions have the same residual arity by cardinality of the finite slots. Composing their equivalences gives a slot permutation. Symmetry transports the identity from the chosen decomposition to each other one. The forward direction specializes the definition.

**Theorem 1.7 (Every algorithm satisfies exchange over a finite field).**

$$\operatorname{HasAlgorithm}\left(\mu\right) \Rightarrow \operatorname{FrobeniusExchange}\left(q, \mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Let q be the cardinality of the finite field K. For each linear form ℓ the two scalar coefficients have factors ℓ(u) raised to q times ℓ(v), or ℓ(v) raised to q times ℓ(u), with the same product from the residual slots. Raising a field element to q fixes it. This direction uses neither finite dimension nor a separate symmetry hypothesis.

**Theorem 1.8 (Every symmetric map over an infinite field has an algorithm).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Let K be infinite. Choose a finite basis for V and index the data by the multiplicities of basis tuples. Symmetry gives a well-defined vector value for each multiplicity function. A linear form annihilating the scalar evaluation vectors would give a homogeneous polynomial that vanishes everywhere. Mathlib's homogeneous vanishing theorem forces each coefficient to be zero, so the evaluation vectors span.

A finite spanning family expresses each coordinate vector. Combining those scalar coefficients with the vector data produces weights in W. The resulting algorithm and the original map agree on all basis tuples, so Module.Basis.ext_multilinear proves equality. This works in every characteristic, including characteristic two.

**Theorem 1.9 (The homogeneous evaluation bound includes the field size).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(m \le q \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_le_card` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Assume finite-dimensional V and let q be the cardinality of K. The same homogeneous vanishing theorem applies to total degree m ≤ q over a finite field of size q. Homogeneity gives the endpoint m = q. The algorithm still has arbitrary vector weights in W.

**Theorem 1.10 (Exchange suffices in every finite-field arity).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{FrobeniusExchange}\left(q, \mu\right) \Rightarrow \operatorname{HasAlgorithm}\left(\mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_frobenius_exchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

Assume finite-dimensional V and let q be the cardinality of K. Preserve exponent zero and replace each positive exponent a by 1 + ((a − 1) mod (q − 1)). Evaluation is unchanged and every reduced exponent is less than q. Mathlib's bounded-degree evaluation theorem gives linear independence of the distinct reduced monomials as functions.

Two equal reductions of fixed total degree have the same support and the same total number of blocks of q − 1 remaining above the residues. Moving a block between two supported coordinates preserves the basis value by exchange. These moves connect the two block allocations. This proves the fixed-degree relation used from Appendix A.8, which credits the homogeneous projective vanishing ideal to Mercier and Rolland. The scalar evaluation vectors then interpolate the well-defined vector data on the reduced exponents.

**Theorem 1.11 (The finite-field algorithm criterion).**

$$\operatorname{IsSymmetric}\left(\mu\right) \Rightarrow \left(\operatorname{HasAlgorithm}\left(\mu\right) \Leftrightarrow \operatorname{FrobeniusExchange}\left(q, \mu\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_iff_frobenius_exchange` (`✓ std3`). ∎

*Citation.* Hugues Randriambololona (2015). *On products and powers of linear codes under componentwise multiplication*. DOI: [10.1090/conm/637/12749](https://doi.org/10.1090/conm/637/12749). URL: <https://arxiv.org/html/1312.0022v3>.

*Commentary.*

With q the cardinality of K, the two directions give Appendix A.7 for every symmetric multilinear map from a finite-dimensional source, in every arity. Interpolation handles an arbitrary codomain directly and needs no choice of a codomain basis. The criterion applies to individual maps above the field-size bound.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.FrobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.HasAlgorithm`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.IsSymmetric`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.Product`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.exchangeTuple`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.frobeniusExchange_iff_on_split`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_iff_frobenius_exchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_frobenius_exchange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_infinite`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.hasAlgorithm_of_le_card`
