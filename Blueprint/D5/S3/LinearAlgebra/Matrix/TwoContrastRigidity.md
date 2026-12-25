# Matrix Rigidity from Two Signed Contrasts

## Abstract

Uniform success of a signed two-contrast test on five distinct indices forces the second matrix to be constant off the diagonal in each column and the first matrix to have equal positive paired gaps.

**Definition 1.1 (Successful sign test).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Good`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Good` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the contrast of larger absolute value, choosing the first when the magnitudes agree. The selected contrast must be strictly positive. Equivalently the sum is positive, or the sum is zero and the first contrast is positive.

**Definition 1.2 (Uniform success).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Uniform`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Uniform` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any five distinct indices x, y, w, t, z, form the first contrast from the difference between rows x and y of column x in the first table and the difference between rows y and w of column t in the second table. The second contrast uses the same row differences in columns y and z, respectively. Both contrasts enter one signed test.

**Theorem 1.3 (Six-ordering obstruction).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.six_orderings`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.six_orderings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep t and z fixed and order x, y and w in six ways. The six sums of the two contrasts total zero. If all six orderings succeed, the sum at each ordering must vanish and its first contrast must be strictly positive. Conversely, if each sum vanishes and each first contrast is strictly positive, all six succeed. If even one ordering has unequal magnitudes, at most five can succeed.

**Theorem 1.4 (Classification in one table order).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.uniform_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.uniform_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The carrier has at least five elements, and the coefficients lie in a linearly ordered commutative ring. The second matrix must be constant off the diagonal in each column. For every distinct pair x, y, the diagonal gain over row y in column x of the first matrix equals the diagonal gain over row x in column y. The common gain for that pair is strictly positive.

Under uniform success the six-ordering cancellation makes every contrast pair have zero sum and positive first contrast. Swap the first two indices of each ordering to cancel the first table. Changing the third index shows that the sum of any two columns of the second table agrees across rows outside those columns. For any two distinct rows, three other columns suffice to recover each column separately from these pair sums.

With the column background of the second table canceled, the contrast sum and the first contrast give exactly the paired gap conditions. They also imply uniform success. A carrier with fewer than five elements has no admissible five-tuple. For example the two zero tables on four labels satisfy the universal tests, although neither has positive diagonal gaps or a positive diagonal increment.

**Theorem 1.5 (Classification in both table orders).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.both_orders_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.both_orders_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each matrix now has columnwise constant off-diagonal entries and equal positive paired gains. In each table, subtract the off-diagonal background in every column. All diagonal increments then agree and are positive. The two tables can have different increments. Such matrices satisfy the tests in both orders.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Good`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.Uniform`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.both_orders_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.six_orderings`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.uniform_iff`
