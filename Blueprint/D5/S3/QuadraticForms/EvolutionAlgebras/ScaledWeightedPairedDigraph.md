# Row-scaled weighted paired digraph products

## Abstract

Row-scaled weighted paired digraph products and their permutation corners.

Over a commutative ring, each vertex is represented by two tagged basis vectors e(v) and f(v). The left and right constant products in positive arity are d(v)·(e(v) + f(v) + Σ(w) b(v,w)e(w)) and d(v)·e(v), respectively. Mixed basis tuples vanish. These products form a basis because the weighted paired product basis is scaled by units.

**Definition 1.1 (Scaled product basis).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.productBasis`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.productBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scale each vector in the weighted paired product basis by the unit of its vertex.

**Theorem 1.2 (Constant products).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_constant`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In positive arity the product of identical natural basis vectors is the corresponding vector of the scaled product basis.

**Theorem 1.3 (Change of coefficient ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_map`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying a ring map to the output gives the product of the mapped inputs with the mapped weights and row units.

**Definition 1.4 (Graph permutation and source phases).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.Parameters`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.Parameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The phase a(v) is a unit with power a(v)^(m−1) = d(v)/d(σ(v)). The equation b(v,w)a(w) = a(v)b(σ(v),σ(w)) holds for every ordered pair.

**Theorem 1.5 (Paired coordinate action).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionLinear_apply`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionLinear_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On either tag at the destination σ(v), the output coordinate is a(v) times the input coordinate at the corresponding tag at v.

**Definition 1.6 (Constructing the paired automorphism).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionAut`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionAut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In positive arity the parameter equations suffice for an automorphism of the scaled product over any commutative ring, including the zero ring.

**Theorem 1.7 (Canonical permutation corners).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.monomial`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In arity at least two the matrices of an automorphism and its inverse determine a complete orthogonal idempotent partition indexed by row permutations.

**Theorem 1.8 (Recovering the scaled parameters).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.classify_corner`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.classify_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the graph is loopless, each edge weight is a unit, and each weight is zero off the edge relation. On every nonzero corner of an automorphism in arity at least two, these hypotheses recover a graph automorphism σ. The corner row permutation is the inverse of its paired permutation. The projected action agrees with the paired coordinate action of unit phases satisfying the power and weight equations with the projected row units and weights.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.Parameters`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.actionLinear_apply`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.classify_corner`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.monomial`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.productBasis`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_constant`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ScaledWeightedPairedDigraph.product_map`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints](WeightedPairedDigraphRingPoints.md)
