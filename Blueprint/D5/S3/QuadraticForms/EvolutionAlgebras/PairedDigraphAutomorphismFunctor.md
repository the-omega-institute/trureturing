# Base change and the coordinate ring

## Abstract

Entrywise base change and an integral coordinate ring for paired digraph automorphisms.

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

**Definition 1.4 (The representing coordinate ring).**

$$\operatorname{Hom}\left(\operatorname{CoordinateRing}\left(m\right), B\right) \sim \operatorname{Aut}\left(B\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointsIso` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over the integers take one variable z and one variable qσ for each graph automorphism. Impose z^(m−1) = 1, ∑σ qσ = 1 and qσqτ = 0 for distinct σ and τ. Multiplying the sum relation by qσ proves each qσ is idempotent. Positivity of m−1 gives an inverse for z. Evaluating on these variables gives all maps out of this quotient and naturality identifies these maps with the underlying points of the automorphism functor.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.baseChange_matrix`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.coordinatePointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.graphPointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.mapParametersHom_apply`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints](PairedDigraphRingPoints.md)
