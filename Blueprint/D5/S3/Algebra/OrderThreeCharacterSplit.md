# Joint characters of commuting cubic actions

## Abstract

Joint characters of commuting cubic actions

**Theorem 1.1 (Split the nontrivial diagonal character).**

Lean statement: `D5/S3/Algebra/OrderThreeCharacterSplit.split_diagonal_character`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/OrderThreeCharacterSplit.split_diagonal_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let w satisfy w² + w + 1 = 0 over a field of characteristic two. A vector on which the product of two commuting cubic actions acts by w decomposes into the joint characters (1,w), (w,1), and (w²,w²).

The three components are explicit weighted sums of the vector and its two images under the first action. Their characters for the second action follow from the diagonal eigenvalue.

For two coordinate triples in the nine-cube, this decomposition separates the two sectors with one nontrivial character from the sector where both characters are w². Recording whether each triple has weight one or two in the latter sector gives two shape coordinates alongside the three unpermuted coordinates.

## References

- Truth anchor: `D5/S3/Algebra/OrderThreeCharacterSplit.split_diagonal_character`
