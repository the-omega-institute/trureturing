# Barry's Conjecture 10

## Abstract

The integer Hankel transform of the coefficients of 1−X/r(X²) has period four.

**Definition 1.1 (The Rueppel series).**

$$\operatorname{r}\left(X\right) = \sum_{k=0}^{\infty} X^{2^{k}-1}$$

*Formalization.* `D5/S3/Combinatorics/Hankel/BarryConjecture10.rueppel` (`✓ std3`).

*Citation.* Paul Barry (2021). *Conjectures and results on some generalized Rueppel sequences*. DOI: [10.48550/arXiv.2107.00442](https://doi.org/10.48550/arXiv.2107.00442). URL: <https://arxiv.org/abs/2107.00442v2>.

*Commentary.*

The series belongs to the ring of integer formal power series. Its constant coefficient is one, so its reciprocal exists in that ring. The exponent at k=0 is zero.

**Theorem 1.2 (The all-index Hankel determinant).**

$$\forall n\in\mathbb{N},\quad\operatorname{det}\left(\left[[X^{i+j}] (1-\frac{X}{\operatorname{r}\left(X^{2}\right)})\right]_{0 \le i, j \le n}\right) = \begin{cases}1&n \equiv 0 \pmod{4}\\-1&n \equiv 1 \pmod{4} \lor n \equiv 2 \pmod{4}\\0&n \equiv 3 \pmod{4}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/BarryConjecture10.barry_conjecture_10` (`✓ std3`). ∎

*Resolves.* `Problems/barry-2021-rueppel-hankel-conjecture-10` (proved) by `D5/S3/Combinatorics/Hankel/BarryConjecture10.barry_conjecture_10`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barry-2021-rueppel-hankel-conjecture-10","declaration_gid":"D5/S3/Combinatorics/Hankel/BarryConjecture10.barry_conjecture_10","resolution_kind":"proved"} -->

*Citation.* Paul Barry (2021). *Conjectures and results on some generalized Rueppel sequences*. DOI: [10.48550/arXiv.2107.00442](https://doi.org/10.48550/arXiv.2107.00442). URL: <https://arxiv.org/abs/2107.00442v2>.

*Commentary.*

The matrix has n+1 rows and columns, with both indices running from zero to n. Coefficients are taken in the formal series 1−X/r(X²). Substituting X² in the reciprocal of r gives the reciprocal of r(X²), since substitution preserves multiplication and one.

Write Hₘˢ(g) for the size-m matrix with entries given by coefficient i+j+s of g. Let b=1/r. Congruence by the lower unit triangular Toeplitz matrix of r turns Hₘ¹(b) into −Hₘ¹(r). For size m+1 at shift zero the same congruence gives the diagonal blocks 1 and −Hₘ²(r). The Toeplitz determinant is one, so these congruences give signed identities for the reciprocal determinants.

The Rueppel coefficients at odd indices reproduce the original sequence, and the only nonzero coefficient at an even index is the constant term. Parity reordering and induction give squared determinants one at shifts zero and one. At shift two the diagonal parity blocks vanish. Equal parity block sizes give squared determinant one, and unequal sizes give zero. The empty determinant is one. For the signed shift-two evaluation, Cigler (arXiv:1803.05164v2, §3.2, equation (3.6) and the formula following it, pp. 19–20) gives d(2k,2)=(−1)ᵏ and d(2k+1,2)=0, where the first argument is the matrix size. The proof uses the square of this evaluation.

The parity reindexings come from SunA006077Binary. The equal-sized cross blocks use SunA006077.cross_block_det. Taking A=0 and B=C=I in this identity gives the sign of the block swap.

For the target series, index zero has coefficient one, positive even indices have coefficient zero, and coefficient 2j+1 is −bⱼ. Parity reordering and the reciprocal identities give h₂ₖ=(−1)ᵏ. For h₂ₖ₊₁, the determinant is −1 when k is even and zero when k is odd. These cases give the four residues in the statement, including h₀=1.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/BarryConjecture10.barry_conjecture_10`
- Truth anchor: `D5/S3/Combinatorics/Hankel/BarryConjecture10.rueppel`
- Dependency: [D5/S3/Combinatorics/Hankel/SunA006077Binary](SunA006077Binary.md)
