# Rational ranks at every level

## Abstract

Ranks of the rational matrices of left multiplication by a sum of two basis vectors, at every level and for every pair of indices.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Two indices are independent, written $\operatorname{I}(a, b)$, when they are distinct and both nonzero. The integer $\nu_{n}(a, b)$ is defined by halving. At level zero it is zero. At level $n + 1$ put $h = 2^{n}$ and reduce both indices modulo $h$. If the indices lie in the same half of the interval from $0$ to $2 h - 1$, the value is twice the value of the residues at level $n$. If they lie in opposite halves and the residues are independent, it is $h - 4$ minus twice that value. It is zero in the remaining case.

Take $F = \mathbb{Q}$ and the standard algebras. Let $L_{n}(a, b)$ be the matrix of left multiplication by $e_{a} + e_{b}$ in the ordered basis of $A_{n}$. For $a \neq b$ its entries are $0$, $1$ and $-1$. For $a = b$ it is twice a matrix with one entry $1$ or $-1$ in each row and column and zeros elsewhere.

**Theorem 1.1 (The rank for every pair of indices).**

$$\forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad \operatorname{rank} L_{n}(a, b) + \nu_{n}(a, b) = 2^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices.left_rank_add_nu` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For $a = b$ the integer $\nu_{n}(a, a)$ is $0$ and the matrix is invertible. For $n = 3$ the integer $\nu_{3}(a, b)$ vanishes for all pairs, and the rank is $8$. This contains `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank`, where one index is below $4$ and the other is not. For $n = 4$, $a = i$ and $b = 8 + j$ with $i, j < 8$, the rank is $12$ when $i, j$ are distinct and nonzero and $16$ otherwise, which is `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank`.

For $a \neq b$ the nullity of the matrix is given by `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard`, and rank plus nullity is the dimension. For $a = b$ the element is $2 e_{a}$, and multiplication by it only permutes the coordinates and multiplies them by $2$ or $-2$.

**Theorem 1.2 (The number of nonsingular blocks).**

$$\forall n \in \mathbb{N}, \quad \forall i, j < 2^{n}, \quad \lvert \{ p < 2^{n} \mid \pi(p) \lambda(p) \neq \mu(p) \gamma(p) \} \rvert + \nu_{n+1}(i, 2^{n} + j) = 2^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices.card_nonsingular_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left multiplication by $e_{i} + e_{2^{n} + j}$ in the algebra with $2^{n+1}$ basis vectors decomposes, after a permutation of rows and columns, into $2^{n}$ blocks of size two, indexed by $p < 2^{n}$. The block of $p$ has the diagonal entries $\pi(p) = \sigma_{n+1}(i, p)$ and $\lambda(p) = \sigma_{n+1}(i, 2^{n} + p')$ and the other two entries $\mu(p) = \sigma_{n+1}(2^{n} + j, 2^{n} + p')$ and $\gamma(p) = \sigma_{n+1}(2^{n} + j, p)$, where $p' = \operatorname{xor}(p, \operatorname{xor}(i, j))$ and $\sigma_{n+1}(a, b)$ is the sign of the basis product $e_{a} e_{b}$.

By `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank` the rank of this matrix is $2^{n}$ plus the number of blocks with nonzero determinant. Comparison with the rank formula above evaluates that number.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices.card_nonsingular_blocks`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/RationalMatrices.left_rank_add_nu`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard`
- Dependency: [D5/S3/Algebra/CayleyDicksonCrossHalfRank](../CayleyDicksonCrossHalfRank.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank](TwoTermRank.md)
