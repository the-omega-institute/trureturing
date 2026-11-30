# Minimality of the A235270 diagonal recurrence

## Abstract

The rational annihilator ideal of the A235270 diagonal.

**Definition 1.1 (The positive-index diagonal).**

$$\forall n: \mathbb{N}, \operatorname{F}\left(n\right)=2\cdot L_{3}\left(n+1, n+1\right)$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.diagonal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2014). *OEIS A235270 — Constant-stress square arrays*. URL: <https://oeis.org/A235270>.

*Commentary.*

L₃(h,w) counts indexed grids of side lengths h+1 and w+1 with entries from zero through three and sum three in every contiguous 2×2 block. The count is cast to the rationals. The existing count_eq with M=4 and d=3 identifies F(n) with the constant-stress count C(4,5,n+1,n+1).

**Definition 1.2 (The annihilator polynomial).**

$$P=(X-1)(X^{2}-2)(X^{2}-3)(X^{2}-4)(X^{2}-6)(X^{2}-8)$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.diagonalPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2014). *OEIS A235270 — Constant-stress square arrays*. URL: <https://oeis.org/A235270>.

*Commentary.*

The indeterminate acts as forward shift on the diagonal, advancing both square indices by one.

**Theorem 1.3 (All rational annihilators).**

$$\operatorname{Monic}\left(P\right) \land \operatorname{natDegree}\left(P\right)=11 \land \forall Q: \mathbb{Q}[X], (\forall n: \mathbb{N}, \sum_{j \in \operatorname{supp}\left(Q\right)} \operatorname{coeff}\left(Q, j\right)\cdot \operatorname{F}\left(n+j\right)=0) \iff P \mid Q$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.a235270_annihilates_iff_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2014). *OEIS A235270 — Constant-stress square arrays*. URL: <https://oeis.org/A235270>.

*Commentary.*

For the source sequence f(n) = 2L₃(n,n) starting at index one, F(n) = f(n+1). OEIS A235270 records the signed recurrence empirically. The theorem a235270_order11 proves that P annihilates F.

For each factor B of P, apply the complementary product P/B in the shift to obtain a sequence g. Any annihilator of F annihilates g, so its remainder modulo B also annihilates g. For X−1, g(0)=1680 rules out a nonzero constant remainder.

For X²−r, a remainder a+bX yields two equations at indices zero and one, with g(2)=r g(0). The squareSequence_expansion gives a nonzero determinant r g(0)²−g(1)² for each r, including r=4. Thus both coefficients vanish. Pairwise coprimality combines the factor divisibilities.

The law includes the zero polynomial. Every nonzero annihilator has degree at least eleven, and P is the unique monic annihilator of degree eleven.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.a235270_annihilates_iff_dvd`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.diagonal`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality.diagonalPolynomial`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalRecurrence](HardinA235270DiagonalRecurrence.md)
