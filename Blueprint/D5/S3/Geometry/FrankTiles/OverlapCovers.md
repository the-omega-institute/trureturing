# Exact covers and the real frontier

## Abstract

Covers of signed overlaps and the exact description of the tile frontier.

**Definition 1.1 (Full overlap radius).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlapRadius`

*Formalization.* `D5/S3/Geometry/FrankTiles/OverlapCovers.overlapRadius` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The largest absolute displacement of an actual integer overlap is floor((M+1)/2).

**Definition 1.2 (Forward word displacement).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.forwardWordDisplacement`

*Formalization.* `D5/S3/Geometry/FrankTiles/OverlapCovers.forwardWordDisplacement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For the two length-n words d,e stored in reverse chronological order, the final forward displacement is 3^n s + wordValue(k,d)-wordValue(k,e).

**Theorem 1.3 (Forward and reverse word accounting).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.run_reverse_forward_word`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.run_reverse_forward_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

From t=forwardWordDisplacement(k,n,s,d,e), the reverse run with input e returns exactly (s,d). The words d,e are stored in reverse chronological order and the residue rule determines every output.

**Theorem 1.4 (Exact labelled forward word count).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.folded_forward_word_count`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.folded_forward_word_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For positive core heights i,j, the number of ordered length-n word pairs ending at absolute height j from i equals the (i,j) entry of the nth power of the forward contact matrix.

**Theorem 1.5 (Every overlap point has a cylinder).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_cylinder_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_cylinder_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For any length n, a point in O_s is carried by a reversed digit word from an actual terminal overlap in the full integer displacement range.

**Theorem 1.6 (Exact finite signed cylinder decomposition).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_eq_signed_cylinders`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_eq_signed_cylinders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For all k,n,s, take each terminal integer t between -floor((M+1)/2) and floor((M+1)/2) and each reverse word w whose run starting at t ends at s. The union of wordHomeomorph(k,w) applied to O_t equals O_s. Both the pointwise witnesses and the reverse inclusions are proved.

**Theorem 1.7 (Cylinder diameter at depth n).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.cylinder_diam`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.cylinder_diam` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The diameter of the affine image of the whole tile under a length-n word is the tile diameter divided by 3^n.

**Theorem 1.8 (Every nonzero overlap is null).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.volume_overlap_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.volume_overlap_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Let R=floor((M+1)/2) and N=2R+1. For every initial integer in the full overlap range at least one length-N word is absorbed. The range is invariant, so at length Nb at most (3^N-1)^b words survive from each state. The exact cylinder decomposition covers any nonzero overlap by at most (2R+1)(3^N-1)^b affine tile copies, each of length at most ((M+1)/2)·3^(-Nb). The total volume bound tends to zero because (3^N-1)/3^N<1. This includes all orders and singleton endpoint states.

**Theorem 1.9 (Empty interiors of nonzero overlaps).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.nonzeroIntegerOverlapsHaveEmptyInterior`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.nonzeroIntegerOverlapsHaveEmptyInterior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Lebesgue-null subsets of the real line have empty interior, so the condition required by the frontier formula holds at every order.

**Theorem 1.10 (Exact real boundary decomposition).**

Lean statement: `D5/S3/Geometry/FrankTiles/OverlapCovers.frontier_tile_eq_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/OverlapCovers.frontier_tile_eq_overlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every natural k the frontier of K_k is exactly the finite union of O_s over all nonzero integer displacements with nonempty overlap. Compactness, covering by integer translates, regular closedness, and the overlap nullity establish this geometric identity.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.cylinder_diam`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.folded_forward_word_count`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.forwardWordDisplacement`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.frontier_tile_eq_overlaps`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.nonzeroIntegerOverlapsHaveEmptyInterior`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlapRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_cylinder_witness`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.overlap_eq_signed_cylinders`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.run_reverse_forward_word`
- Truth anchor: `D5/S3/Geometry/FrankTiles/OverlapCovers.volume_overlap_eq_zero`
- Dependency: [D5/S3/Geometry/FrankTiles/ContactRadius](ContactRadius.md)
- Dependency: [D5/S3/Geometry/FrankTiles/IntegerOverlaps](IntegerOverlaps.md)
