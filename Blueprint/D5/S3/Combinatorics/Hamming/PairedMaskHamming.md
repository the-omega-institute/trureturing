# Minimum Hamming Distance with Paired Mask Histograms

## Abstract

The minimum Hamming distance between finite paired-cell tables with prescribed marked masks and unmarked color totals.

Rows have two ordered cells. Each cell uses one of three colors. A summary records the four counts of row masks for the distinguished color and the two counts of the remaining colors across all cells.

**Definition 1.1 (Ordered mask counts).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.histogram`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.histogram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each Boolean pair records presence of the distinguished color in the left and right positions respectively. The histogram counts rows of each type.

**Definition 1.2 (Binary distance bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binaryBound`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binaryBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write L and R for the marked counts in the two columns, and S for the number of rows with exactly one marked cell. The bound D is the larger of the absolute split-count difference and the sum of the two absolute column-count differences.

**Theorem 1.3 (Sharp binary distance).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binary_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binary_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julie Delon, Julien Rabin, Yann Gousseau (2010). *Transportation Distances on the Circle and Applications*. DOI: [10.48550/arXiv.0906.5499](https://doi.org/10.48550/arXiv.0906.5499). URL: <https://arxiv.org/abs/0906.5499>.

*Acknowledgement.* Türkü Özlüm Çelik, Asgar Jamneshan, Guido Montúfar, Bernd Sturmfels, Lorenzo Venturello (2020). *Wasserstein Distance to Independence Models*. DOI: [10.48550/arXiv.2003.06725](https://doi.org/10.48550/arXiv.2003.06725). URL: <https://arxiv.org/abs/2003.06725>.

*Commentary.*

If both mask histograms sum to the size of the finite row set, every pair of realizing Boolean tables has cellwise Hamming distance at least D, and some pair attains D.

Each column and the split-row indicator give lower bounds. The mask types form a square in Gray order. Cut at a median of the four cumulative differences and align the integer masses in the resulting path order. The sum of the three absolute cut imbalances is at most D, since the three ways to pair the four cumulative values give the split-count difference and the sum and difference of the column-count differences. This construction gives an actual pair of tables even when the row set is empty.

**Definition 1.4 (Three-color summary).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Summary`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Summary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The summary contains the four marked-mask counts and the global totals K and O for the two unmarked colors.

**Definition 1.5 (Feasible summaries).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Feasible`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Feasible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four histogram counts sum to the number of rows and K plus O equals the number of unmarked cells.

**Definition 1.6 (Realizing a summary).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Realizes`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Realizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual distinguished-color mask has the given histogram and the actual unmarked colors have the given totals.

**Definition 1.7 (Completion of fixed masks).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.completionBound`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.completionBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let d be the distance between the fixed masks and let B be the absolute difference between their signed K minus O color imbalances. The completion bound is the larger of d and the natural quotient of d+B by two. On feasible masks the numerator is even, since both d and B have the parity of the difference of the numbers of unmarked cells.

**Theorem 1.8 (Sharp completion for fixed masks).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.fixed_mask_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/PairedMaskHamming.fixed_mask_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On any finite cell set, for any two fixed masks and unmarked color totals that sum to the corresponding unmarked counts, every completion has distance at least the completion bound and some completion attains it. The numerator of the half-sum is even.

A mask mismatch contributes one forced error and can change the signed imbalance by one. A mismatch between the two unmarked colors can change the signed imbalance by two. For attainment, reserve as many common unmarked cells as possible for matching colors, up to the minimum total of that color across the two tables. Fill the remaining unmarked cells on each side separately. These choices attain the lower bound including when one color is absent.

**Definition 1.9 (Minimum from summaries).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.bound`

*Formalization.* `D5/S3/Combinatorics/Hamming/PairedMaskHamming.bound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use binary distance D in the fixed-mask completion bound. The completion bound is nondecreasing in the mask distance.

**Theorem 1.10 (Attained minimum over realizing tables).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.minimum_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/PairedMaskHamming.minimum_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two feasible summaries on any finite row set, every pair of realizing three-color tables has cellwise Hamming distance at least the bound and some pair attains it. The numerator of the half-sum is even.

Take the optimal binary alignment and complete it optimally. Conversely any pair of tables has mask distance at least D. For parity, each term in the binary maximum has the parity of the difference of the two unmarked totals, which is also the parity of the absolute difference of K minus O.

**Theorem 1.11 (Feasibility is exact).**

Lean statement: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/PairedMaskHamming.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A summary is feasible if and only if some table on the specified finite row set realizes it.

A realizing table partitions its rows by mask and its unmarked cells by color. Conversely, apply the attained minimum to two copies of the same feasible summary.

The cyclic median construction is the discrete circular transport formula of Delon, Rabin and Gousseau, Section 2.2.3. The normalized binary distance is also given by the two-bit Hamming Wasserstein unit ball in Example 3 of Celik, Jamneshan, Montufar, Sturmfels and Venturello. The integer alignment and common-cell completion above describe the exact finite-table problem.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Feasible`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Realizes`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.Summary`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binaryBound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.binary_minimum`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.completionBound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.fixed_mask_minimum`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.histogram`
- Truth anchor: `D5/S3/Combinatorics/Hamming/PairedMaskHamming.minimum_distance`
