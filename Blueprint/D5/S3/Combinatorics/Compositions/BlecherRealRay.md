# Northwest illumination of square cells

## Abstract

The boundary rule for real northwest rays and the aggregate lit-square limit.

**Definition 1.1 (Square-cell illumination).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit`

*Formalization.* `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Section 3, p. 161, calls an occupied square shaded when at most one point on its boundary is lit. RealCellLit requires two distinct points of the closed boundary whose northwest rays miss all open cell interiors.

**Theorem 1.2 (Agreement with the arithmetic cell test).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

A clear ray in the open west edge extends to the lower endpoint. A clear ray in the open exposed top edge extends to the left endpoint. Both statements use integral predecessor cutoffs. The square blocks the interiors of its east and south edges, and an occupied square above blocks the interior of a covered top edge.

When the arithmetic test fails, a clear point must be the upper-left corner or the upper-right corner, and the two cases are mutually exclusive. For example, the top square of the second column in 3 + 2 has a single grazing upper-right corner and is shaded.

**Theorem 1.3 (A fully visible unit edge).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_hasLitUnitEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_hasLitUnitEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

For every occupied square, the two-point test is equivalent to a visible closed unit edge, including both endpoints. The arithmetic test supplies either the west edge or the exposed top edge.

**Theorem 1.4 (At least two visible corners).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_two_visible_corners`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_two_visible_corners` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Apply the real-ray lattice-corner criterion to each of the four corners. The lattice cell theorem then gives the threshold of two.

**Theorem 1.5 (Equality of the aggregate numerators).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

At each weight, sum the pointwise equal counts over the occupied squares of every ordered composition.

**Theorem 1.6 (The lit-square series at the original weight).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellSeries_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellSeries_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

The coefficient of q to the power n counts illuminated squares at the original weight n, as in the definition of G₂(q) in Theorem 7, p. 163. The coefficient equals the corresponding lattice-model total.

**Theorem 1.7 (The denominator counts composition–square pairs).**

Lean statement: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Each composition contributes its weight in squares. At positive weight n there are 2 raised to n − 1 compositions. The aggregate denominator is their product with n. At zero the empty composition contributes zero squares.

**Theorem 1.8 (The northwest-lit fraction tends to three eighths).**

$$\operatorname{Tendsto}\left((fun (n: \mathbb{N}) \mapsto \frac{(\operatorname{totalRealCells}\left(n\right): \mathbb{R})}{(\operatorname{totalBargraphCells}\left(n\right): \mathbb{R})}), atTop, \operatorname{nhds}\left(\frac{3}{8}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aubrey Blecher, Arnold Knopfmacher, and Michael Mays (2025). *Casting light on integer compositions*. DOI: [10.1007/s00010-024-01094-w](https://doi.org/10.1007/s00010-024-01094-w). URL: <https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18>.

*Commentary.*

Conjecture 32, p. 172, states that the proportion of cells lit by northwest light in compositions of n tends to 3/8. The numerator counts squares lit under the real boundary rule, and the denominator counts all composition–square pairs at that weight.

At each positive weight the quotient also equals the expected lit fraction of a uniformly chosen composition because every composition has the same number of squares. The Lean sequence uses real division at weight zero, where there is no geometric proportion.

The equality of the two numerators and the exact pair count identify the quotient with the lattice-count sequence. Its finite bounds squeeze the limit to 3/8 along the natural numbers.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.RealCellLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_hasLitUnitEdge`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_two_visible_corners`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellSeries_coeff`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells`
- Truth anchor: `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto`
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit](BlecherIlluminationLimit.md)
- Dependency: [D5/S3/Combinatorics/Compositions/BlecherRealRayCorner](BlecherRealRayCorner.md)
