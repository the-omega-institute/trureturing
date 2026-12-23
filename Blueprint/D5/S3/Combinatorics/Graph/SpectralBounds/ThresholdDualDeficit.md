# A tridiagonal spectral deficit bound

## Abstract

Separated nonpositive directions bound the diagonal deficit of a tridiagonal matrix.

**Definition 1.1 (Diagonal deficit).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The deficit of an integer diagonal is the sum of 3 minus each entry.

**Definition 1.2 (Right boundary).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.RightBoundary`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.RightBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty tail is allowed. A nonempty tail has positive entries before its last entry, which is at least minus one.

**Theorem 1.3 (Deficit of a concatenation).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The deficits of two lists add under concatenation.

**Definition 1.4 (Symmetric tridiagonal matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The input list supplies the diagonal. Consecutive indices have the given real coupling, and all other off-diagonal entries are zero.

**Theorem 1.5 (Hermitian symmetry).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The tridiagonal matrix is Hermitian for every real coupling and integer diagonal.

**Theorem 1.6 (Deficit controlled by nonpositive eigenvalues).**

$$W\left(d\right) \le 6 \cdot r + 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.concrete_spectral_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every diagonal entry is at least minus one. Applying the right-boundary condition to the tail makes every interior entry positive. Write W(d) for the diagonal deficit and r for the number of nonpositive eigenvalues at coupling square root of two, counted with multiplicity.

Along a positive-pivot prefix the accumulated deficit is at most two. At deficit two the last pivot is at most one, and at deficit one it is at most two. Cut the prefix at the first nonpositive pivot and skip the next coordinate before restarting. This produces nonpositive directions with disjoint, nonadjacent supports. The accounting charges at most six per cut, with a single allowance of two covering the terminal positive prefix or the extra cost of skipping the right endpoint.

The retained directions span a nonpositive subspace. Its dimension is at most the number of nonpositive eigenvalues because a larger subspace would intersect the positive eigenspace nontrivially.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.RightBoundary`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.concrete_spectral_deficit`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.deficit_append`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit.tridiagonal_hermitian`
