# The real digit tile and its integer overlaps

## Abstract

The real digit-series tile, integer translates, and the overlap recursion.

**Definition 1.1 (Convergent real digit series).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.expansion`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.expansion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a stream w of digit codes, sum digitValue(k,w_j)·3^(-j-1) over natural j starting at zero. The digit values are bounded and the geometric weights sum to one half.

**Definition 1.2 (The digit tile in the real line).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile` (`✓ std3`).

*Citation.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The set is the range of the real expansion over every digit stream. It is the compact attractor of the three maps x ↦ (x+d)/3 with d in {-1,0,3k+1}, as in equations (1)–(2) of the source.

**Definition 1.3 (Integer-translate overlap).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For integer s, the overlap O_s is the set of real x with x in K_k and x-s in K_k, equivalently the intersection of K_k with K_k+s.

**Theorem 1.4 (Opposite overlap by translation).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_neg_eq_image`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_neg_eq_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

O_(-s) is the image of O_s under x ↦ x-s. Thus folding signs preserves the geometry up to translation.

**Theorem 1.5 (The signed overlap recursion).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_overlap_iff_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_overlap_iff_forward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A real x lies in O_s exactly when some digit codes d,e give 3x-digitValue(k,e) in O_(3s+digitValue(k,d)-digitValue(k,e)). Splitting the first digits of the two series proves both directions.

**Theorem 1.6 (All core overlaps occur).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_of_bounded`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_of_bounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For each integer s with |s| ≤ floor(M/2), O_s is nonempty. The bounded digit-pair recursion supplies two infinite series realizing the displacement.

**Theorem 1.7 (The enclosing real interval).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Every point lies between -1/2 and M/2, and constant digit streams give both extreme points.

**Theorem 1.8 (No larger displacements).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_displacement_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_displacement_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If O_s is nonempty, its absolute integer displacement is at most floor((M+1)/2), by the two endpoint bounds.

**Theorem 1.9 (The two odd-M endpoint overlaps).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.odd_extreme_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.odd_extreme_overlaps` (`✓ std3`). ∎

*Citation.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If 2s=M+1, then O_s is the singleton {M/2} and O_(-s) the singleton {-1/2}. These are exactly the additional extremes when M is odd.

**Theorem 1.10 (Exact integer overlap range).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every integer s, O_s is nonempty exactly when |s| ≤ floor((M+1)/2). The core is realized by infinite bounded paths, and any remaining extreme is attained by endpoint streams.

**Theorem 1.11 (Positive endpoint labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.positive_extreme_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.positive_extreme_forward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If 2s=M+1, the next-state overlap from s is nonempty exactly for codes d=2 and e=1, the actual digits -1 and M.

**Theorem 1.12 (Negative endpoint labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.negative_extreme_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.negative_extreme_forward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If 2s=M+1, the next-state overlap from -s is nonempty exactly for codes d=1 and e=2.

**Theorem 1.13 (Continuity of the coding map).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.continuous_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.continuous_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The digit-series expansion is continuous on the product of the finite digit alphabets because the partial sums converge uniformly by the geometric bound.

**Theorem 1.14 (Compactness of the digit tile).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_isCompact`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_isCompact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The finite digit alphabet is compact and the product of all digit coordinates is compact. Its image under the continuous expansion is compact.

**Definition 1.15 (Affine scaled tile image).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a least-significant-first word w of length n, the affine homeomorphism sends y to (wordValue(k,w)+y)/3^n. Its inverse multiplies by 3^n and subtracts wordValue(k,w).

**Theorem 1.16 (Affine cylinder evaluation).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The word homeomorphism acts by (wordValue(k,w)+y)/3^n at every real y.

**Theorem 1.17 (Cylinder images lie in the tile).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.word_image_subset_tile`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.word_image_subset_tile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Applying the word homeomorphism to the whole tile gives a subset of the tile by attaching the reversed word as the chronological prefix.

**Definition 1.18 (Integer translates).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The translate at s consists of x for which x-s lies in the tile.

**Theorem 1.19 (Integer translates cover the line).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate_iUnion_eq_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate_iUnion_eq_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The union over all integer s of K_k+s is the entire real line. The complete digit residues give finite representatives, and compactness gives the limiting cover.

**Theorem 1.20 (The tile is regular closed).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.closure_interior_tile`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.closure_interior_tile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The closure of the interior equals the tile. Coverage by countably many closed integer translates and the Baire category theorem give nonempty interior, and the shrinking affine copies give interior points arbitrarily near every tile point.

**Definition 1.21 (The nonzero overlap indices).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.nonzeroOverlapIndices`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.nonzeroOverlapIndices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Use the integer displacements in the full endpoint range, with zero removed.

**Theorem 1.22 (The finite boundary index set).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_nonzeroOverlapIndices`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_nonzeroOverlapIndices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The index set contains exactly the nonzero integers with nonempty overlap.

**Theorem 1.23 (Every frontier point meets a translate).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_subset_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_subset_overlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The frontier is contained in the union of the finitely many nonzero integer overlaps, using the integer coverage and local finiteness of translates.

**Definition 1.24 (The geometric overlap condition).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.NonzeroIntegerOverlapsHaveEmptyInterior`

*Formalization.* `D5/S3/Geometry/FrankTiles/IntegerOverlaps.NonzeroIntegerOverlapsHaveEmptyInterior` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Every nonzero integer overlap has empty interior in the real line.

**Theorem 1.25 (Boundary equality under empty-interior overlaps).**

Lean statement: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_eq_finite_union_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_eq_finite_union_overlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

If all nonzero integer overlaps have empty interior, then the frontier equals their finite union. Regular closedness shows why an interior intersection would contradict the hypothesis. The empty-interior condition is discharged by volume_overlap_eq_zero in OverlapCovers.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.NonzeroIntegerOverlapsHaveEmptyInterior`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.closure_interior_tile`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.continuous_expansion`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.expansion`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_eq_finite_union_overlaps`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.frontier_tile_subset_overlaps`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.integerTranslate_iUnion_eq_univ`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_nonzeroOverlapIndices`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.mem_overlap_iff_forward`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.negative_extreme_forward`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.nonzeroOverlapIndices`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.odd_extreme_overlaps`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_displacement_bound`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_neg_eq_image`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_iff`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap_nonempty_of_bounded`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.positive_extreme_forward`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_bounds`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile_isCompact`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.wordHomeomorph_apply`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.word_image_subset_tile`
- Dependency: [D5/S3/Geometry/FrankTiles/ContactGraph](ContactGraph.md)
