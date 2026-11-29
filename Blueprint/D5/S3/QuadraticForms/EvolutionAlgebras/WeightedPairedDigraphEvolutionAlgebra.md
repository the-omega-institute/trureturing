# Weighted paired digraph evolution algebras over a field

## Abstract

Weighted paired digraphs have perfect products and explicit field automorphisms.

Let K be a field and V a finite vertex set. The coordinate space has a pair of basis vectors eᵥ and fᵥ for each vertex v. A weight w(v,u) is a scalar in K. For the classification, the relation R has no loops and w(v,u) is nonzero exactly when R(v,u) holds.

**Definition 1.1 (The basis of constant products).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.productBasis`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.productBasis` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Let W send a coordinate vector a to the vector with u-coordinate ∑ᵥ w(v,u)a(v). Transport the coordinate basis along (a,b) ↦ ((I + W)a + b,a). The inverse sends (c,d) to (d,c − (I + W)d).

**Definition 1.2 (The weighted multilinear product).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For arity m, multiply the m input coordinates at each basis index and use this scalar as the coefficient of the corresponding transported basis vector. Every mixed basis tuple has product zero.

**Theorem 1.3 (The constant product on the first copy).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_e`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_e` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, the product of m copies of eᵥ is eᵥ + fᵥ + ∑ᵤ w(v,u)eᵤ.

**Theorem 1.4 (The constant product on the second copy).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_f`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_f` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, the product of m copies of fᵥ is eᵥ. Together the two families of constant products span the algebra.

**Definition 1.5 (Admissible permutations and phases).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.Parameters`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.Parameters` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A parameter consists of a directed graph automorphism σ and a phase λ(v) at each vertex, with λ(v)^(m−1) = 1. For every v and u the weight identity is w(v,u)λ(u) = λ(v)w(σ(v),σ(u)).

**Theorem 1.6 (Every field automorphism is a weighted paired permutation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.classify`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m ≥ 2 and a loopless relation with exact weight support, every product-preserving linear equivalence acts by an admissible parameter. It sends eᵥ to λ(v)e at σ(v) and fᵥ to λ(v)f at σ(v). Independence of the constant products gives monomiality. The support loops identify the first copy, and its matching edges force the same permutation on the second copy. The loop coefficients impose the root condition. The matching coefficients impose equality of the two phases at each vertex. With one vertex and diagonal weight −1, the two constant products are fᵥ and eᵥ. Swapping the tags then preserves the product.

**Definition 1.7 (The automorphism defined by an admissible parameter).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over a commutative ring, for m > 0 each admissible parameter defines a product-preserving linear equivalence. The weight equations preserve constant tuples and the permutation preserves mixed tuples.

**Theorem 1.8 (Action on the two coordinate vectors).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut_basis`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, the automorphism sends eᵥ to λ(v)e at σ(v) and fᵥ to λ(v)f at σ(v).

**Definition 1.9 (The full field automorphism set).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.parametersEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.parametersEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

If m ≥ 2 and the relation is loopless with exact weight support, the forward action is a bijection from admissible parameters onto the actual automorphisms. Each image of a first-copy basis vector determines its target index and its nonzero phase.

**Theorem 1.10 (A scalar relates any two lifts of a permutation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.phase_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.phase_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over a commutative ring, suppose all directed edge weights are units and every vertex is related to a base vertex v₀ by the equivalence relation generated by the edges. Given two admissible parameters over the same σ, there is a unique scalar ζ with ζ^(m−1) = 1 such that the first phase equals ζ times the second phase at every vertex. Cancelling the common unit edge weight equates the ratios at its endpoints. The equality propagates along paths with edges traversed in either direction.

**Definition 1.11 (Realization by a prescribed group action).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.automorphismMulEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.automorphismMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Let H act by graph permutations and admissible phases. The phase for gh at v is the phase for g at the image of v under h times the phase for h at v. Assume m ≥ 2, looplessness, exact weight support, and a base vertex weakly connected to every vertex. If the parameters distinguish elements of H, the permutations cover every liftable permutation, and the kernel of the permutation action realizes every scalar root, the action induces a group isomorphism from H to the full field automorphism group.

**Definition 1.12 (Simplicity of a multilinear product).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.IsSimple`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.IsSimple` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The span of the products is nonzero and every subspace that absorbs products whenever it contains any one input is either zero or the whole space.

**Theorem 1.13 (Simplicity is equivalent to strong connectivity of the weight support).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m ≥ 2 and a nonempty finite vertex set, the product is simple exactly when every vertex can reach every other along directed edges v → u with w(v,u) nonzero. This includes arbitrary diagonal weights. If a root cannot reach some vertex, the coordinate subspace on both tags of the reachable vertices is a nonzero proper absorbing subspace. Conversely, a nonzero coordinate of an ideal element isolates the corresponding constant product. The matched coordinates connect the two tags. An edge between distinct vertices has coefficient w(v,u) and propagates membership to the first-tag constant product of its target. A selfloop keeps the current vertex. Strong connectivity gives every constant product, which together span the whole coordinate space.

**Theorem 1.14 (Simplicity under directed strong connectivity).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A strongly connected loopless graph with exact nonzero weight support gives a simple product.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.IsSimple`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.Parameters`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.actionAut_basis`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.automorphismMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.classify`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.parametersEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.phase_fiber`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.productBasis`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_e`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.product_f`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.simple_iff`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints](PairedDigraphRingPoints.md)
