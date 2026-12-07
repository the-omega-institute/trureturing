# Finite differences for the excedance matrix

## Abstract

Two unit forward differences compute the entries of the integral excedance matrix.

**Definition 1.1 (The integral excedance matrix).**

Lean statement: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.excedanceMatrix`

*Formalization.* `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.excedanceMatrix` (`✓ std3`).

*Citation.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

In equation (8.1), the integral free algebra on a and b is quotiented by ba = ab + a + b. For natural m and n, sum each word having m copies of a and n copies of b once. Definition 8.1 takes the coefficient of a to the power i times b to the power j in the ordered basis expansion of this sum. The row i runs from zero to m and the column j from zero to n.

**Definition 1.2 (The iterated difference coefficient).**

Lean statement: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.differenceEntry`

*Formalization.* `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.differenceEntry` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Use rational polynomials in the ordered symbols X and Y with central weights s and t. Let each forward difference shift its named symbol by one and subtract the original polynomial. One operator step sends f to (sX + tY)f plus (X + Y) times (s times the Y difference of f plus t times the X difference of f) divided by two. Apply m + n steps to one, then extract the coefficient with exponents (m,n) in (s,t) and (i,j) in (X,Y).

**Theorem 1.3 (Every matrix entry by two differences).**

Lean statement: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.matrix_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.matrix_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

For all natural m and n, every entry of the integral excedance matrix, cast to the rationals, equals the corresponding iterated difference coefficient. This gives the two-difference characterization asked for in Question 9.10 of Ehrenborg, Happ, Hedmark and Hettle.

A polynomial action and its ordered-word inverse identify the quotient with the module of polynomials in X and Y. The two nontrivial generator actions follow by induction from the defining relation. Left and right multiplication by sa + tb coincide on each power of sa + tb. Their average therefore transports these powers to the iterates of the difference operator. The weight coefficient selects exactly the words with the prescribed counts.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.differenceEntry`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.excedanceMatrix`
- Truth anchor: `D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences.matrix_entry`
