# The minimum three-row obstruction in integral U₅

## Abstract

Three is the minimum size of a pairwise distance-six family in integral U₅ with no common length-three right fit.

Integral U₅ is the group of upper triangular integer matrices with diagonal entries one. A letter is a conjugate of a signed elementary transvection at a first-superdiagonal entry. Word distance at most k means that XY⁻¹ is a product of at most k letters.

**Theorem 1.1 (The normalized rank-one rectangles are exactly the letters).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/GroupAndMetric.isConjElem_iff_rankOneLetter`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/GroupAndMetric.isConjElem_iff_rankOneLetter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A conjugate has a signed rank-one increment supported on the rectangle across its axis. Its normalized column and row have pivot entries one. Conversely the conjugating column and inverse row can be set independently in disjoint triangular blocks.

**Theorem 1.2 (Horizontal norm is bounded by word length).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.horiz_l1_le_wordLen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.horiz_l1_le_wordLen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first superdiagonal adds under multiplication. Each letter contributes one signed unit, so summing absolute values bounds the horizontal norm by the number of factors.

**Theorem 1.3 (Two rows admit a common length-three right fit).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.two_rows_admit_length_three_fit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.two_rows_admit_length_three_fit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split a word of length at most six for XY⁻¹ into UV with both lengths at most three. Right multiplication by Y⁻¹V⁻¹ sends X and Y to U and V⁻¹.

**Theorem 1.4 (The three explicit rows have pairwise distance at most six).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_pairwise_dist_le_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_pairwise_dist_le_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rows A, B and C have columnwise strict-upper coordinates (0,1,−1,0,1,0,1,1,0,2), (0,1,1,0,2,0,−1,4,−1,−2) and (0,0,0,1,1,3,0,0,0,0). Each of AB⁻¹, AC⁻¹ and BC⁻¹ is checked by multiplying an explicit ordered list of six letters.

**Theorem 1.5 (The three rows have no common length-three right fit).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_no_length_three_fit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_no_length_three_fit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The horizontal length bound forces the translating multiplier to have zero first superdiagonal. The exact signed multiplicities then follow by applying a linear functional that attains three on each translated row and is bounded by one on every letter.

Write u, v and s for multiplier entries 13, 14 and 24 modulo two. A single axis-two letter and two axis-four letters require entry 14 to be the product of entries 13 and 24 modulo two. For A and B this gives v = (1 + u)(1 + s) and v = (1 + u)s. All three letters for C lie on axis three, which forces u = 0. The two equations for v then differ by one.

**Theorem 1.6 (The exact minimum obstruction size is three).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.integral_u5_min_obstruction_size_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.integral_u5_min_obstruction_size_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The empty family fits with the identity and a singleton fits with its inverse. The two-row factor split gives the remaining smaller case, and the three displayed rows give the obstruction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/GroupAndMetric.isConjElem_iff_rankOneLetter`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.horiz_l1_le_wordLen`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.integral_u5_min_obstruction_size_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_no_length_three_fit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.three_row_witness_pairwise_dist_le_six`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction.two_rows_admit_length_three_fit`
