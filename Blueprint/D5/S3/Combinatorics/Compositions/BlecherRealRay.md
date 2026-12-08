# Northwest illumination of square cells

## Abstract

The boundary rule for real northwest rays and the aggregate lit-square limit.

**Definition 1.1 (Square-cell illumination).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For a composition of natural weight n, the square in column j at bottom height b is occupied when j is below the composition length and b is below the column height. RealCellLit requires an occupied square and two distinct points of its closed boundary whose northwest rays miss all open cell interiors. Section 3, p. 161, calls the square shaded when at most one boundary point is lit.

**Theorem 1.2 (Agreement with the arithmetic cell test).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A clear ray in the open west edge extends to the lower endpoint. A clear ray in the open exposed top edge extends to the left endpoint. Both statements use integral predecessor cutoffs. The square blocks the interiors of its east and south edges, and an occupied square above blocks the interior of a covered top edge.

When the arithmetic test fails, a clear point must be the upper-left corner or the upper-right corner, and the two cases are mutually exclusive. For example, the top square of the second column in 3 + 2 has a single grazing upper-right corner and is shaded.

Conversely, the arithmetic test supplies a visible west edge or a visible exposed top edge. Its endpoints give two distinct visible boundary points.

**Definition 1.3 (Total number of squares lit by real rays).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For each ordered composition of natural weight n, count the bottom heights from zero up to the height of each column, exclusive, that satisfy RealCellLit. Sum these counts over all columns of all the compositions.

**Theorem 1.4 (Equality of the aggregate numerators).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

At each weight, sum the pointwise equal counts over the occupied squares of every ordered composition.

**Definition 1.5 (Total number of squares in all bargraphs).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For each ordered composition of natural weight n, count all bottom heights from zero up to the height of each column, exclusive. Sum these counts over all columns of all the compositions.

**Theorem 1.6 (The denominator counts composition–square pairs).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Each composition contributes its weight in squares. At positive weight n there are 2 raised to n − 1 compositions. The aggregate denominator is their product with n. At zero the empty composition contributes zero squares.

**Theorem 1.7 (The northwest-lit fraction tends to three eighths).**

$$\operatorname{Tendsto}\left((fun (n: \mathbb{N}) \mapsto \frac{(\operatorname{totalRealCells}\left(n\right): \mathbb{R})}{(\operatorname{totalBargraphCells}\left(n\right): \mathbb{R})}), atTop, \operatorname{nhds}\left(\frac{3}{8}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto` (`✓ std3`). ∎

*Resolves.* `Problems/blecher-knopfmacher-mays-2025-conjecture-32` (proved) by `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"blecher-knopfmacher-mays-2025-conjecture-32","declaration_gid":"D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Conjecture 32, p. 172, states that the proportion of cells lit by northwest light in compositions of n tends to 3/8. The numerator counts squares lit under the real boundary rule, and the denominator counts all composition–square pairs at that weight.

At each positive weight the quotient also equals the expected lit fraction of a uniformly chosen composition because every composition has the same number of squares. The Lean sequence uses real division at weight zero, where there is no geometric proportion.

The equality of the two numerators and the exact pair count identify the quotient with the lattice-count sequence. Its finite bounds squeeze the limit to 3/8 along the natural numbers.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit](BlecherIlluminationLimit.md)
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherRealRayCorner](BlecherRealRayCorner.md)
