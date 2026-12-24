# Factors of odd complete graph direct products

## Abstract

The odd complete graph direct product splits into base matchings and residual Hamilton cycles.

**Definition 1.1 (Column permutations at all odd orders).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The column permutation is the corresponding exceptional witness at order five or seven and the uniform witness from order nine onward.

**Theorem 1.2 (Distinguished column offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness_half`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the distinguished input and output by four gives two and three, respectively, in all three cases of the column permutation.

**Definition 1.3 (Offset bijection at each transition).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Rotate each Walecki row cycle to start at its antipodal transition. The successive base shifts are 1, 1, −2, then 1 and −1 in pairs. Each shift is a unit modulo the odd column order. After permuting the residual labels at just the second transition, multiplication by the shift carries the base and residual labels bijectively to the nonzero column offsets.

**Theorem 1.4 (Base offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_base`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base label uses the shift itself.

**Theorem 1.5 (Residual offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A residual label contributes its product with the base shift. The second transition uses the permuted label in this product.

**Definition 1.6 (Exact edge indexing).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edgeEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edgeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unordered row pair determines its unique Walecki transition and thus an orientation of the product edge. The source column and oriented nonzero offset then determine the remaining indices.

**Theorem 1.7 (Factor subgraphs).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.factorGraph_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.factorGraph_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every factor edge is an actual edge of the direct product.

**Theorem 1.8 (Unique factor of every edge).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edge_existsUnique_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edge_existsUnique_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All base labels give one factor. Each residual factor has its own row cycle and residual label. The edge indexing determines exactly one of these labels for every edge.

**Theorem 1.9 (One base neighbor in each other row).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.base_existsUnique_neighbor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.base_existsUnique_neighbor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unique oriented transition between two rows gives a column translation from the source row to the target row and its inverse in the other direction.

**Theorem 1.10 (Column displacement and lap order).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base shifts sum to zero. Changing the second transition adds the permuted label minus the original label to each lap. The column at a vertex is its first-lap prefix plus the lap index times this unit. This parametrizes the vertices bijectively at composite odd column orders as well.

**Theorem 1.11 (Residual successor at the lap boundary).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The residual edge advances the row position. At the closing transition it also increments the lap index.

**Definition 1.12 (Residual Hamilton cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Flattening the lap and row position gives the usual cyclic order on the product number of vertices. Its image has exactly the edges of the residual factor.

**Theorem 1.13 (Native edge at a cyclic index).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The successor edge at a flattened lap index is the native edge with that row transition, residual label and source column.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.base_existsUnique_neighbor`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.columnWitness_half`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edgeEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.edge_existsUnique_factor`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.factorGraph_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.lapVertices_step`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_base`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.offsets_residual`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors.residualCycleIso_step`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/ColumnPermutation](ColumnPermutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/Walecki](Walecki.md)
