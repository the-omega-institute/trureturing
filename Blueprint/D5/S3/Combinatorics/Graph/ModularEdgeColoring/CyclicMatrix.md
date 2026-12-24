# Cyclic color multiplicities

## Abstract

Cyclic color multiplicities

**Definition 1.1 (Cyclic multiplicity matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness`

*Formalization.* `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For 0 < t < k, write n = 2k − t, r = floor(kt/n), and s = t − r. When t ≥ 2, the t high rows use r cyclic distinguished colors and all k − r ordinary colors. A high row adds k copies of its own distinguished color. The low rows use cyclic intervals of r distinguished colors starting at consecutive multiples of r, as well as all k − r ordinary colors. When t = 1, r = 0 and the high row uses its distinguished color k + 1 times and k − 1 ordinary colors once each. The low rows use all k ordinary colors. The cyclic construction is due to GPT Pro.

**Theorem 1.2 (Ceiling of the palette increment).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ t ≤ k, the increment t − r equals the ceiling of the rational quotient t(k − t)/(2k − t). At t = 0 and t = k the increment is zero, including k = t = 0 under Lean’s division-by-zero convention.

**Theorem 1.3 (Number of rows).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural k and t there are t high rows and 2(k − t) low rows, with subtraction truncated at zero. The total is t + 2(k − t), which equals 2k − t when t ≤ k.

**Theorem 1.4 (Number of colors).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For t ≤ k, the t distinguished and k − r ordinary columns give k + s colors. At t = 0 and t = k the count is k. For k = 2 and t = 3 there are three columns while k + s is two.

**Theorem 1.5 (Nonnegative multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries of the integer matrix are natural multiplicities.

**Theorem 1.6 (Row capacity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The high and low row sums are respectively 2k and k.

**Theorem 1.7 (Column capacity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every column of a witness has total multiplicity at most 2k. In the cyclic construction for 2 ≤ t < k, a distinguished column gets one heavy contribution of k, exactly r high-row incidences and at most the ceiling of the average low-row load. In the construction for t = 1, the distinguished column gets k + 1 from the single high row and zero from the low rows. An ordinary column has at most one occurrence per row.

**Theorem 1.8 (Total multiplicity).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The t high rows contribute 2k each and the 2(k − t) low rows contribute k each. With natural subtraction the total is 2k(t + (k − t)) for every k and t. It equals 2k² when t ≤ k.

**Theorem 1.9 (Modular multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive entry is 1 or k + 1 and satisfies entry % k = 1 % k for every natural modulus k.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.col_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.entry_mod`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_col`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_row`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.intMatrix_total`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.row_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.sParam_ceiling`
- Truth anchor: `D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.witness`
