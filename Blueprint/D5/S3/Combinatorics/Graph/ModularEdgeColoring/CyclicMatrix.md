# Cyclic color multiplicities

## Abstract

Cyclic color multiplicities

**Definition 1.1 (Cyclic multiplicity matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write n = 2k − t, r = floor(kt/n), and s = t − r. The t high rows use r cyclic distinguished colors and all k − r ordinary colors. A high row adds k copies of its own distinguished color. The low rows use cyclic intervals starting at consecutive multiples of r. For t = 1 the high row uses its distinguished color k + 1 times and k − 1 ordinary colors once each. The low rows use all k ordinary colors. The cyclic construction is due to GPT Pro.

**Theorem 1.2 (Ceiling of the palette increment).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The increment t − r equals the ceiling of the rational number t(k − t)/(2k − t).

**Theorem 1.3 (Number of rows).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are t high rows and twice k − t low rows, giving 2k − t rows.

**Theorem 1.4 (Number of colors).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The t distinguished and k − r ordinary columns give k + s colors.

**Theorem 1.5 (Row count for regular padding).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rows contain at least k distinct indices.

**Theorem 1.6 (Column count for regular padding).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card_ge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The columns contain at least k distinct indices.

**Theorem 1.7 (Nonnegative multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries of the integer matrix are natural multiplicities.

**Theorem 1.8 (Row capacity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The high and low row sums are respectively 2k and k.

**Theorem 1.9 (Column capacity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A distinguished column gets one heavy contribution of k, exactly r high-row incidences and at most the ceiling of the average low-row load. An ordinary column has at most one occurrence per row.

**Theorem 1.10 (Total multiplicity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding t high row sums and 2(k − t) low row sums gives 2k².

**Theorem 1.11 (Modular multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive entry is 1 or k + 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card_ge`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card_ge`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness`
