# Barry's Conjecture 27 on Riordan row polynomials

## Abstract

Barry's production gives the conjectured rising-product row polynomials.

Section 8 of Barry's arXiv:2108.13537v1 uses zero-based indices. Fin(N) contains 0 through N−1. All matrix entries are integers and all row polynomials belong to the integer polynomial ring. C embeds integers as constants, val is the natural index of a finite index, and ite selects its second or third argument according to its first argument.

**Definition 1.1 (Finite Pascal matrix).**

$$\forall N: \mathbb{N}, \forall i: \operatorname{Fin}\left(N\right), \forall j: \operatorname{Fin}\left(N\right), \operatorname{pascal}\left(N, i, j\right) = \operatorname{choose}\left(\operatorname{val}\left(i\right), \operatorname{val}\left(j\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.pascal` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The entry in row i and column j is the binomial coefficient, including zero when j exceeds i.

**Definition 1.2 (Signed Pascal matrix).**

$$\forall N: \mathbb{N}, \forall i: \operatorname{Fin}\left(N\right), \forall j: \operatorname{Fin}\left(N\right), \operatorname{signedPascal}\left(N, i, j\right) = (0 - 1)^{\operatorname{val}\left(i\right) - \operatorname{val}\left(j\right)} \cdot \operatorname{choose}\left(\operatorname{val}\left(i\right), \operatorname{val}\left(j\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.signedPascal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The exponent uses natural subtraction. Above the diagonal the binomial coefficient vanishes.

**Definition 1.3 (Off-diagonal first row).**

$$\forall N: \mathbb{N}, \forall i: \operatorname{Fin}\left(N\right), \forall j: \operatorname{Fin}\left(N\right), \operatorname{firstRowUpdate}\left(N, i, j\right) = \operatorname{ite}\left((\operatorname{val}\left(i\right) = 0) \land (\operatorname{val}\left(j\right) \ne 0), 1, 0\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.firstRowUpdate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The update has square zero because its nonzero entries have row zero and nonzero column.

**Definition 1.4 (Source tilde-Sigma).**

$$\forall N: \mathbb{N}, \operatorname{firstRowOnes}\left(N\right) = 1 + \operatorname{firstRowUpdate}\left(N\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.firstRowOnes` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

This is the identity plus the off-diagonal first-row update. For N>0 its first row consists of ones.

**Definition 1.5 (Principal block of the source product).**

$$\forall N: \mathbb{N}, \operatorname{sourceBlock}\left(N\right) = \operatorname{pascal}\left(N\right) \cdot \operatorname{firstRowOnes}\left(N\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.sourceBlock` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The finite product implements Pascal multiplied on the right by tilde-Sigma. Pascal has finite row support, so principal truncation preserves the product entries.

**Theorem 1.6 (Inverse of the source block).**

$$\forall N: \mathbb{N}, (\operatorname{sourceBlock}\left(N\right))^{0 - 1} = (1 - \operatorname{firstRowUpdate}\left(N\right)) \cdot \operatorname{signedPascal}\left(N\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/BarryConjecture27.sourceBlock_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The product of Pascal and signed Pascal is the identity by the alternating binomial convolution. Square-zero cancellation gives the inverse of tilde-Sigma. Multiplying the two right inverses in reverse order proves the displayed inverse in every dimension.

**Definition 1.7 (Finite row as a polynomial).**

$$\forall N: \mathbb{N}, \forall r: \operatorname{Fin}\left(N\right) \to \mathbb{Z}, \operatorname{rowPolynomial}\left(r\right) = \sum_{i \in \operatorname{Fin}\left(N\right)} (\operatorname{C}\left(\operatorname{r}\left(i\right)\right) \cdot X^{\operatorname{val}\left(i\right)})$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

Column k contributes to the coefficient of X to the kth power.

**Theorem 1.8 (Coefficient and zero padding).**

$$\forall N: \mathbb{N}, \forall r: \operatorname{Fin}\left(N\right) \to \mathbb{Z}, \forall k: \mathbb{N}, \operatorname{coeff}\left(\operatorname{rowPolynomial}\left(r\right), k\right) = \operatorname{ite}\left(k < N, \operatorname{r}\left(\operatorname{index}\left(k, N\right)\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowPolynomial_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The index(k,N) is the finite index of k in the branch k<N. Outside that branch the coefficient is zero.

**Definition 1.9 (Collected row from the actual inverse).**

$$\forall r: \mathbb{N}, \operatorname{inverseRow}\left(r\right) = \operatorname{rowPolynomial}\left(\operatorname{row}\left((\operatorname{sourceBlock}\left(r + 1\right))^{0 - 1}, 0\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.inverseRow` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

Array A in the source collects row zero of the inverse of the (r+1)-square source block.

**Theorem 1.10 (Polynomial of a collected inverse row).**

$$\forall r: \mathbb{N}, \operatorname{inverseRow}\left(r\right) = 1 - \sum_{0 \le j < r} ((X - 1)^{j + 1})$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/BarryConjecture27.inverseRow_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The signed Pascal row indexed by j is the binomial expansion of (X−1)^j. Row zero of the update inverse weights the zero row by one and each positive row by minus one.

**Definition 1.11 (Production matrix after deleting row zero).**

$$\forall i: \mathbb{N}, \forall k: \mathbb{N}, \operatorname{production}\left(i, k\right) = \operatorname{ite}\left(k < i + 2, \operatorname{entry}\left((\operatorname{sourceBlock}\left(i + 2\right))^{0 - 1}, 0, \operatorname{index}\left(k, i + 2\right)\right), 0\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.production` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

Row i of the production matrix is the collected inverse row i+1, padded beyond column i+1.

**Definition 1.12 (Linear extension of production).**

$$productionOp = \operatorname{lsum}\left(i \mapsto \operatorname{smulRight}\left(id, \operatorname{inverseRow}\left(i + 1\right)\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.productionOp` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

Polynomial.lsum extends the map from monomials with integer coefficients linearly. The map smulRight(id,inverseRow(i+1)) sends an integer coefficient to its scalar multiple of the corresponding inverse row.

**Definition 1.13 (Unit row and right multiplication).**

$$(\forall k: \mathbb{N}, \operatorname{generatedRow}\left(0, k\right) = \operatorname{ite}\left(k = 0, 1, 0\right)) \land (\forall n: \mathbb{N}, \forall k: \mathbb{N}, \operatorname{generatedRow}\left(n + 1, k\right) = \sum_{0 \le i < n + 1} (\operatorname{generatedRow}\left(n, i\right) \cdot \operatorname{production}\left(i, k\right)))$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.generatedRow` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The generated array begins with the unit row. Each new row is the previous row times the production matrix on the right. Row i of the production matrix vanishes beyond column i+1, so generated row n vanishes beyond column n.

**Definition 1.14 (Generated row polynomials).**

$$\forall n: \mathbb{N}, \operatorname{rowSum}\left(n\right) = \operatorname{rowPolynomial}\left(k \in \operatorname{Fin}\left(n + 1\right) \mapsto \operatorname{generatedRow}\left(n, \operatorname{val}\left(k\right)\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowSum` (`✓ std3`).

*Citation.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

The coefficient recursion agrees in every column with iteration of productionOp from one. The degree bound on that iterate identifies the finite row polynomial with the entire iterate.

**Theorem 1.15 (Conjecture 27).**

$$\forall n: \mathbb{N}, \operatorname{rowSum}\left(n\right) = 1 + (1 - X) \cdot \sum_{0 \le i < n} (\prod_{0 \le j < i} ((1 - X + \operatorname{C}\left(j\right))))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/BarryConjecture27.conjecture27` (`✓ std3`). ∎

*Resolves.* `Problems/barry-2021-riordan-production-row-polynomials` (proved) by `D5/S1/Recurrence/Algebraic/BarryConjecture27.conjecture27`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barry-2021-riordan-production-row-polynomials","declaration_gid":"D5/S1/Recurrence/Algebraic/BarryConjecture27.conjecture27","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Paul Barry (2021). *On the partial sums of Riordan arrays*. URL: <https://arxiv.org/abs/2108.13537v1>.

*Commentary.*

Write T for productionOp. Differences of successive inverse-row polynomials give T((1−X)f)=(1−X)^2 f(X−1) by linearity. The rising Pochhammer recurrence under X↦X−1, together with T(1)=1+(1−X), gives the formula by induction. The empty sum at n=0 gives one. The rising product agrees with the source's displayed degree-three polynomial.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.conjecture27`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.firstRowOnes`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.firstRowUpdate`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.generatedRow`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.inverseRow`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.inverseRow_formula`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.pascal`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.production`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.productionOp`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowPolynomial`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowPolynomial_coeff`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.rowSum`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.signedPascal`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.sourceBlock`
- Truth anchor: `D5/S1/Recurrence/Algebraic/BarryConjecture27.sourceBlock_inverse`
