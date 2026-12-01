# Fixed-content rearrangements in the four classes

## Abstract

Fixed-content rearrangements in the four classes

Question (7) of Barrese, Elder, Harris and Simpson asks for rearrangements of a content admitting a strict-run, strict-leader ranking. Use the ordered occupied ranks as the alphabet. Their order agrees with the displayed competition ranks, given by one plus the number of occurrences at smaller labels. Distinct words represent distinct value rearrangements.

The original paper, Theorems 3.6 and 5.1, supplies the unmarked fixed-content totals for weak leaders with weak and strict runs respectively. Run polynomials of strictly flattened Fubini rankings, manuscript at commit 3ea72b8faa21200ed178b328ed83138dc21c9416, supplies the strict-class strict-run marginal. The joint refinement and actual class differences retain both run counts on each word.

**Theorem 1.1 (Joint fixed-content coefficient).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonnegative content f on the finite ordered alphabet, either run comparison c, either leader comparison d, and natural run counts s and t, the finite transfer coefficient at content f and bidegree (s,t) is the number of distinct value words of content f flattened under (c,d) with exactly s strict runs and t weak runs. The transfer sums paths of at most the total content length. The empty path contributes only at zero content and bidegree (0,0).

**Theorem 1.2 (Words admitted by relaxation).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_sub_eq_card_added`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_sub_eq_card_added` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each comparison is retained or relaxed from strict to weak, subtract the original coefficient from the relaxed coefficient at the same content and bidegree. The result counts actual words in the relaxed class that fail the original flattening predicate. A relaxation of run order removes some leaders at ties and hence preserves the required comparison on the remaining leaders.

**Theorem 1.3 (Distinguishing copies).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.labelled_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.labelled_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every content, mode pair and bidegree, the number of words with independently labeled occurrences is the coefficient multiplied by the product of the factorials of the multiplicities.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_eq_card`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.fixedCoeff_sub_eq_card_added`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/FixedRearrangements.labelled_count`
- Dependency: [D5/S3/Combinatorics/FlattenedFubini/RunTransfer](RunTransfer.md)
