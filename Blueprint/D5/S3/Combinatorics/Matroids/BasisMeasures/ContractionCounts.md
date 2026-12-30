# Contraction and uniform basis measures

## Abstract

Contraction counts bases containing independent sets and gives the pairwise correlation inequality for balanced matroids.

**Definition 1.1 (Counting bases).**

Lean statement: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.basisCount`

*Formalization.* `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.basisCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a native matroid M on a type alpha, basisCount M is the Set.ncard of the set of all subsets B of alpha for which M.IsBase B holds. The native ground need not be the whole carrier.

**Definition 1.2 (Prescribing elements of a basis).**

Lean statement: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containingCount`

*Formalization.* `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containingCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every subset S of the same carrier, containingCount M S counts exactly the bases B of M for which S is a subset of B. In particular, the empty prescription counts all bases.

**Definition 1.3 (Balance in every minor).**

Lean statement: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.Balanced`

*Formalization.* `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.Balanced` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Balanced M requires the following inequality in every minor N of M, including N equal to M. For any distinct ground elements e and f forming an independent pair, the product of the numbers of bases of N contracted by the pair and of N is at most the product of the numbers of bases of the two singleton contractions.

**Theorem 1.4 (The contraction bijection).**

Lean statement: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containing_count_eq_contraction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containing_count_eq_contraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every matroid M and every independent subset S, containingCount M S equals basisCount of the contraction of M by S. The forward map removes S from an original basis containing S; the inverse adjoins S to a contraction basis. The contraction-base equivalence and disjointness prove that these maps are mutually inverse. Set.ncard transports along this actual bijection without requiring a finite ambient carrier.

**Theorem 1.5 (Pairwise negative correlation).**

Lean statement: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.balanced_pairwise_negative_correlation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.balanced_pairwise_negative_correlation` (`✓ std3`). ∎

*Citation.* Youngbin Choe and David G. Wagner (2003). *Rayleigh Matroids*. URL: <https://arxiv.org/abs/math/0307096v3>.

*Commentary.*

For every balanced native matroid M and any distinct ground elements e and f, the number of bases containing both elements times the total number of bases is at most the number containing e times the number containing f. For an independent pair, apply balance to the self minor and use the contraction bijection for the pair and the two singletons. For a dependent pair, no basis contains both elements, so the joint count is zero.

For a finite carrier, dividing by the square of the positive total basis count gives the pairwise negative correlation inequality in the uniform basis distribution. Loops, parallel elements, empty or proper grounds and rank zero are included. The integer inequality itself is stated on arbitrary carriers, with the usual Set.ncard convention on infinite sets; no uniform probability distribution is asserted in that setting.

The cited source introduces the minor-count balance condition on its first printed page and places basis measures in a finite probability space on printed page eight. This is the pairwise counting consequence of the classical negative association theorem. The formalization proves this counting implication, rather than the full negative association assertion for arbitrary events.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.Balanced`
- Truth anchor: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.balanced_pairwise_negative_correlation`
- Truth anchor: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.basisCount`
- Truth anchor: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containingCount`
- Truth anchor: `D5/S3/Combinatorics/Matroids/BasisMeasures/ContractionCounts.containing_count_eq_contraction`
