# The exact source matrices

## Abstract

The exact source matrices

**Theorem 1.1 (The literal projective permutation sum).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the usual column action Φ(g)eₓ = e_{g·x}, sum Φ(g) tensor Φ(k) over the set of connections (g,k). This realizes the defining Section 3.1 operator.

**Theorem 1.2 (Inverse pullback on columns).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value at (x,y) is the sum of f(g⁻¹·x,k⁻¹·y) over the distinct connections (g,k).

**Theorem 1.3 (Forward pullback for the transpose).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For B_q transposed, the value at (x,y) is the sum of f(g·x,k·y) over the same set.

**Theorem 1.4 (Coordinate swap).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map (g,k) to (k⁻¹,g⁻¹) sends the first family to itself and exchanges the other two. Reindexing by this map gives the intertwiner between the transpose and column conventions.

**Theorem 1.5 (The exact Cayley adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a vertex u, the outgoing sum is over targets v = cu, as required by the source arc condition vu⁻¹ ∈ C. Pullback along the componentwise projective orbit map carries the transpose action into this adjacency action.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.B_q_mulVec`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.column_intertwines_swap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.forward_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.orbitPullback_intertwines`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra](LinearAlgebra.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42](../RazafimahatratraQuestion42.md)
