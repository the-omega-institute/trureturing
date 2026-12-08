# Northwest light on composition bargraphs

## Abstract

Corner and cell visibility, skew-height records, and marked objects for ordered positive compositions.

**Definition 1.1 (Column height).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The zero-based column height is the corresponding positive part, with value zero beyond the last part.

**Definition 1.2 (Skew height).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.skewHeight`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.skewHeight` (`✓ std3`).

*Citation.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Add the zero-based column index to its height, as in the skew model of §1.

**Definition 1.3 (Maximum of the earlier skew heights).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Take the maximum of the skew heights over the first k columns, using zero for the empty prefix.

**Definition 1.4 (Increase in the maximum).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Subtract the maximum over earlier columns from the current skew height, with natural-number subtraction.

**Definition 1.5 (Strict record).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.StrictRecord`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.StrictRecord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The skew height at the indicated column raises the running maximum.

**Definition 1.6 (Nonfirst jump of at least two).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.LargeJump`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.LargeJump` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The index is positive and the increase in the skew maximum is at least two.

**Definition 1.7 (Northwest visibility of a corner).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.CornerLit`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.CornerLit` (`✓ std3`).

*Citation.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For the corner at abscissa x and height y, each column i to its left must have height plus i + 1 at most x + y. Equality permits tangency. At x = 0 the test is vacuous.

**Definition 1.8 (Northwest visibility of a square).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.CellLit`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.CellLit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A square with bottom b is valid when b is below its column height. It is lit if its lower-left corner is visible, or if its upper-left corner is visible and the square is the top square.

**Definition 1.9 (Visible node heights).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.litNodeHeights`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.litNodeHeights` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The heights lie in the integer interval open at the earlier skew maximum minus the column index and closed at the part height.

**Definition 1.10 (Bottom heights of lit squares).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.litCellBottoms`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.litCellBottoms` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Filter the bottom heights from zero up to the column height, exclusive, by the square visibility test.

**Definition 1.11 (Lit nodes in one composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Sum the number of visible node heights over the columns.

**Definition 1.12 (Lit squares in one composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Sum the cardinalities of the sets of lit square bottoms over the columns.

**Definition 1.13 (Lit columns in one composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.columnCount`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.columnCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Count the columns at which the skew height sets a strict record.

**Definition 1.14 (Nonfirst large jumps in one composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.largeJumpCount`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.largeJumpCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Count the nonfirst columns at which the skew maximum increases by two or more.

**Definition 1.15 (Total lit nodes at a fixed weight).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalNodes`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalNodes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Sum the lit-node count over all ordered positive compositions of n.

**Definition 1.16 (Total lit cells at a fixed weight).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalCells`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalCells` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Sum the lit-square count over all ordered positive compositions of n.

**Definition 1.17 (Total lit columns at a fixed weight).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalColumns`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Sum the strict-record count over all ordered positive compositions of n.

**Definition 1.18 (Replacing a part).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Replace the specified valid part by a positive height. The balance equation fixes the new weight.

**Definition 1.19 (One marked strict record).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedRecord`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedRecord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A composition together with a valid column index at a strict record, including the first column.

**Definition 1.20 (One marked nonfirst strict record).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNonfirstRecord`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNonfirstRecord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A composition with a strict-record column of positive index.

**Definition 1.21 (One marked nonfirst large jump).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedLargeJump`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedLargeJump` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A composition with a nonfirst column where the skew maximum increases by at least two.

**Definition 1.22 (One marked lit node).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNode`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNode` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A composition with a valid column index and a height in that column's visible-node interval.

**Definition 1.23 (Bijection for marked nonfirst jumps).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nonfirstJumpEquiv`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherIllumination.nonfirstJumpEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Decrease the marked part by one to send a nonfirst large jump at weight n + 1 to a nonfirst strict record at weight n. Increasing the same part is the inverse.

**Theorem 1.24 (Height at a valid position).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_eq_getElem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_eq_getElem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

At a valid index the height is the corresponding entry of the list of parts.

**Theorem 1.25 (Positivity of a part).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Each valid column has positive height.

**Theorem 1.26 (Part bounded by the weight).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The height of each valid column is at most the total weight.

**Theorem 1.27 (Test for a strict record).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.strictRecord_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.strictRecord_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A strict record occurs exactly when the current skew height exceeds the maximum over earlier columns.

**Theorem 1.28 (Jump in the first column).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The empty prefix has maximum zero, so the first jump is the first part height.

**Theorem 1.29 (Membership in the visible-node interval).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litNodeHeights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litNodeHeights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For j at most the composition length, membership says the height h is positive and at most the current height, and h + j exceeds the earlier skew maximum.

**Theorem 1.30 (The two-corner visibility test).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellLit_iff_two_corners`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellLit_iff_two_corners` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For a valid square, the visibility test is equivalent to at least two of the four corners being lit. A lower-right corner cannot be lit on a valid square. An upper-right corner can be lit only on a top square. The first column is fully lit because its left edge has no preceding blocker.

**Theorem 1.31 (Membership detects lit squares).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litCellBottoms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litCellBottoms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A bottom height belongs to the filtered set exactly when its square satisfies the visibility test.

**Theorem 1.32 (The total node count telescopes).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount_eq_prefixMax`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount_eq_prefixMax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The total number of lit nodes in a composition is its maximum skew height. Each column contributes the increase in the running maximum.

**Theorem 1.33 (Length bound for lit nodes).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.length_le_nodeCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.length_le_nodeCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The number of parts is at most the node count. For a nonempty composition the last skew height is at least the length.

**Theorem 1.34 (Correction from nodes to cells).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount_add_largeJumpCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount_add_largeJumpCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

In each composition the lit-square count plus the count of nonfirst jumps of size at least two equals the lit-node count. A first column contributes all its squares. In each later column a large jump leaves the lowest corresponding square with only one lit corner.

**Theorem 1.35 (Length after replacing a part).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Changing a valid part leaves the number of columns unchanged.

**Theorem 1.36 (Height at the replaced position).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_replacePart_self`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_replacePart_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The height at the changed index equals the replacement height.

**Theorem 1.37 (Earlier maxima after replacing a part).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax_replacePart`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax_replacePart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Replacing the part at index j preserves the skew maximum over the first k columns whenever k is at most j.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.CellLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.CornerLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.LargeJump`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedLargeJump`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNode`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedNonfirstRecord`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.MarkedRecord`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.StrictRecord`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellCount_add_largeJumpCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.cellLit_iff_two_corners`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.columnCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_eq_getElem`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_le`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_pos`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.height_replacePart_self`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.largeJumpCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.length_le_nodeCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.litCellBottoms`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.litNodeHeights`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litCellBottoms`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.mem_litNodeHeights`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nodeCount_eq_prefixMax`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.nonfirstJumpEquiv`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.prefixMax_replacePart`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.recordJump_zero`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.replacePart_length`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.skewHeight`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.strictRecord_iff`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalCells`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalColumns`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherIllumination.totalNodes`
