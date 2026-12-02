# Base change and the coordinate ring

## Abstract

Base change and the product coordinate algebra for paired digraph automorphisms.

For a finite nonempty strongly connected loopless digraph Γ and arity m ≥ 2, the orthogonal idempotent decomposition classifies the paired-product automorphisms over an arbitrary commutative coefficient ring.

**Theorem 1.1 (Base change on the automorphism matrices).**

$$\operatorname{matrix}\left(\operatorname{baseChange}\left(g, f\right)\right) = \operatorname{mapEntries}\left(g, \operatorname{matrix}\left(f\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.baseChange_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A ring homomorphism sends the matrix of each actual linear equivalence to its entrywise image.

**Theorem 1.2 (Base change on the parameters).**

$$\operatorname{mapParameters}\left(g, \operatorname{pair}\left(z, q\right)\right) = \operatorname{pair}\left(g\left(z\right), g \circ q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.mapParametersHom_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A ring homomorphism applies to the scalar root and to each idempotent in the partition.

**Definition 1.3 (Naturality over all commutative rings).**

$$Parameters \sim Aut$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.graphPointsIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The group-valued functors use the same identity and composition laws as the corresponding ring homomorphisms. The natural isomorphism sends parameters to the actual product-preserving linear equivalence, with the displayed action and convolution.

**Definition 1.4 (The product coordinate algebra).**

$$\forall R \in FiniteStronglyConnectedLooplessDigraph,\; \forall m \in ArityAtLeastTwo,\; \forall K \in CommutativeRing,\; \forall S \in \operatorname{CommutativeAlgebra}\left(K\right),\; \operatorname{AlgHom}\left(K, \operatorname{CoordinateRing}\left(R, K, m\right), S\right) \sim \operatorname{Aut}\left(R, S, m\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For every commutative base ring K and commutative K-algebra S, the representing algebra is K[z]/(z^(m−1)−1) tensored over K with the algebra of K-valued functions on the graph automorphism group. A point evaluates z to a scalar root and the characteristic functions of graph automorphisms to a complete orthogonal idempotent family. The forward map uses the resulting scalar and partition to construct the paired-product automorphism. The inverse recovers the scalar and partition from an automorphism and lifts their evaluations to the tensor product.

**Theorem 1.5 (Naturality of coordinate evaluation).**

$$\forall R \in FiniteStronglyConnectedLooplessDigraph,\; \forall m \in ArityAtLeastTwo,\; \forall K \in CommutativeRing,\; \forall S \in \operatorname{CommutativeAlgebra}\left(K\right),\; \forall T \in \operatorname{CommutativeAlgebra}\left(K\right),\; \forall g \in \operatorname{AlgHom}\left(K, S, T\right),\; \forall f \in \operatorname{AlgHom}\left(K, \operatorname{CoordinateRing}\left(R, K, m\right), S\right),\; \operatorname{eval}\left(R, m, T, g \circ f\right) = \operatorname{baseChange}\left(g, \operatorname{eval}\left(R, m, S, f\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Postcomposition by a K-algebra homomorphism agrees with entrywise base change of the associated automorphism matrix.

**Theorem 1.6 (Multiplication of coordinate points).**

$$\forall R \in FiniteStronglyConnectedLooplessDigraph,\; \forall m \in ArityAtLeastTwo,\; \forall K \in CommutativeRing,\; \forall S \in \operatorname{CommutativeAlgebra}\left(K\right),\; \forall f \in \operatorname{AlgHom}\left(K, \operatorname{CoordinateRing}\left(R, K, m\right), S\right),\; \forall g \in \operatorname{AlgHom}\left(K, \operatorname{CoordinateRing}\left(R, K, m\right), S\right),\; \operatorname{eval}\left(R, m, S, \operatorname{coordinateConvolution}\left(f, g\right)\right) = \operatorname{eval}\left(R, m, S, f\right) \cdot \operatorname{eval}\left(R, m, S, g\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The scalar-root comultiplication takes z to z ⊗ z. The characteristic function at υ maps to the sum of the tensors of characteristic functions at σ and τ over στ = υ. Convolution on the tensor product restricts to these two laws and corresponds to composition of the actual paired-product automorphisms.

**Definition 1.7 (Representation on commutative rings).**

$$\forall R \in FiniteStronglyConnectedLooplessDigraph,\; \forall m \in ArityAtLeastTwo,\; \forall B \in CommutativeRing,\; \operatorname{RingHom}\left(\operatorname{IntegralCoordinateRing}\left(R, m\right), B\right) \sim \operatorname{Aut}\left(R, B, m\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointsIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over the integers, ring homomorphisms from the same product coordinate algebra give the point functor on all commutative rings, including the zero ring, disconnected rings and nonreduced rings.

The survey by Kaygorodov, Martín González and Viruel gives the paired construction, absolute simplicity and finite-group realization in binary arity in Theorem 10. Elduque and Labra give the binary diagonal-group calculation in Theorem 2.7 and the group-scheme exact sequence in Theorem 3.2.

By Frucht's connected simple graph realization theorem, replacing each undirected edge by two arrows realizes any finite group H as the graph factor. For every field K the full schemes in this family are the products μ_(m−1) × H_K, with H_K constant. For fixed m and K, a finite constant scheme G_K occurs exactly when K contains a primitive (m−1)st root and G is isomorphic to C_(m−1) × H for some finite H. For field-valued groups the corresponding direct factor has order |μ_(m−1)(K)|. The conclusion over all finite groups uses Frucht's published theorem. The Lean classification and representation apply to each graph satisfying the stated hypotheses.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.baseChange_matrix`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointEquiv_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.graphPointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.mapParametersHom_apply`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints](PairedDigraphRingPoints.md)
