# Two-term zero divisors

## Abstract

Which sums and differences of two basis vectors are zero divisors in the standard Cayley–Dickson algebras, and how many annihilating pairs there are.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Two indices are independent, written $\operatorname{I}(a, b)$, when they are distinct and both nonzero. The integer $\nu_{n}(a, b)$ is defined by halving. At level zero it is zero. At level $n + 1$ put $h = 2^{n}$ and reduce both indices modulo $h$. If the indices lie in the same half of the interval from $0$ to $2 h - 1$, the value is twice the value of the residues at level $n$. If they lie in opposite halves and the residues are independent, it is $h - 4$ minus twice that value. It is zero in the remaining case.

A left zero divisor is an element $x$ with $x y = 0$ for some $y \neq 0$. Sums and differences of two basis vectors are the simplest candidates. All algebras in this document are standard, and the characteristic of the field is not two.

**Theorem 1.1 (The zero divisor criterion).**

$$\forall F \operatorname{field}, 2 \neq 0 \operatorname{in} F, \quad \forall n, t \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad \forall s \in \{ 1, -1 \}, \quad \operatorname{bit}_{t}(a) \neq \operatorname{bit}_{t}(b) \land (\forall u > t, \quad \operatorname{bit}_{u}(a) = \operatorname{bit}_{u}(b)) \implies ((\exists y \neq 0, \quad (e_{a} + s e_{b}) y = 0) \iff 3 \leq t \land \operatorname{I}(a \operatorname{mod} 2^{t}, b \operatorname{mod} 2^{t})) \land ((\exists y \neq 0, \quad y (e_{a} + s e_{b}) = 0) \iff 3 \leq t \land \operatorname{I}(a \operatorname{mod} 2^{t}, b \operatorname{mod} 2^{t}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.zero_divisor_iff` (`✓ std3`). ∎

*Citation.* Svetlana Zhilina (2021). *Orthogonality graphs of real Cayley-Dickson algebras. Part II: The subgraph on pairs of basis elements*. DOI: [10.1142/S0218196721500338](https://doi.org/10.1142/S0218196721500338). URL: <https://arxiv.org/abs/2608.28163>.

*Commentary.*

The hypothesis says that $t$ is the highest position in which the indices $a$ and $b$ differ. Such a position exists for any two distinct indices. If they lie in opposite halves, $a = i$ and $b = 2^{m} + j$ with $i, j < 2^{m}$, then $t = m$, and the element is a zero divisor exactly when $m \geq 3$ and $i, j$ are distinct and nonzero.

The nullity of left and right multiplication is $\nu_{n}(a, b)$ by `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard`, and `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_ne_zero_iff` decides when this integer is positive.

For real algebras and indices in opposite halves, the first of them nonzero, this is a case of Corollary 3.21 in Zhilina's paper, which also allows the parameter value $1$. The elements $e_{0} + s e_{2^{m} + j}$ have a nonzero real part and are not covered there. Pairs in one half reduce to the smaller algebra in which they first separate.

The characteristic must not be two. Otherwise $(e_{0} + e_{1})^{2} = 1 + 2 e_{1} - 1 = 0$ already in the algebra with two basis vectors, where the criterion with $t = 0$ excludes zero divisors.

**Theorem 1.2 (Indices in opposite halves).**

$$\forall F \operatorname{field}, 2 \neq 0 \operatorname{in} F, \quad \forall m \geq 3, \quad \forall s \in \{ 1, -1 \}, \quad \lvert \{ (i, j) \mid i, j < 2^{m}, \exists y \neq 0, (e_{i} + s e_{2^{m} + j}) y = 0 \} \rvert = (2^{m} - 1)(2^{m} - 2) \land \lvert \{ (i, j) \mid i, j < 2^{m}, \neg \exists y \neq 0, (e_{i} + s e_{2^{m} + j}) y = 0 \} \rvert = 3 \cdot 2^{m} - 2 \land \{ d \neq 0 \mid \exists i, j < 2^{m}, d = \operatorname{dim} \{ y \mid (e_{i} + s e_{2^{m} + j}) y = 0 \} \} = \{ 8 x + 4 \mid x < 2^{m-3} \}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.opposite_half_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svetlana Zhilina (2021). *Orthogonality graphs of real Cayley-Dickson algebras. Part II: The subgraph on pairs of basis elements*. DOI: [10.1142/S0218196721500338](https://doi.org/10.1142/S0218196721500338). URL: <https://arxiv.org/abs/2608.28163>.

*Commentary.*

All products are formed in the standard algebra with $2^{m+1}$ basis vectors. For $m = 3$ there are $42$ zero divisors and $22$ other elements among the $64$ pairs of indices, and the only nonzero nullity is $4$. The rational case $m = 3$ is part of `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_statistics`.

The two counts follow from the criterion, since the independent pairs are the ordered pairs of distinct nonzero indices. For an independent pair the nullity is $2^{m} - 4 - 2 \nu_{m}(i, j)$. The values $\nu_{m}(i, j)$ on independent pairs are all multiples of four below $2^{m-1}$, by `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_distribution` and the example $\nu_{m}(1, 2) = 0$.

Both hypotheses are needed. For $m = 2$ the algebra consists of the octonions over $F$, where none of the $16$ elements is a zero divisor, while the first formula gives $6$. In characteristic two the element $e_{0} + e_{2^{m}}$ has the square $0$, although the pair $(0, 0)$ is not independent.

**Theorem 1.3 (The number of annihilating pairs).**

$$\forall F \operatorname{field}, 2 \neq 0 \operatorname{in} F, \quad \forall n \in \mathbb{N}, \quad 2 \lvert \{ \{ \{ a, b \}, \{ c, d \} \} \mid a, b, c, d < 2^{n+1}, a \neq b, c \neq d, \exists s, t \in \{ 1, -1 \}, (e_{a} + s e_{b})(e_{c} + t e_{d}) = 0 \} \rvert = (2^{n} - 1)(2^{n} - 2)(2^{n} - 4)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.two_mul_ncard_zero_divisor_pairs` (`✓ std3`). ∎

*Citation.* G. P. Wilmot (2025). *Structure of the Cayley-Dickson algebras*. URL: <https://arxiv.org/abs/2505.11747>.

*Commentary.*

The products are formed in the standard algebra with $2^{n+1}$ basis vectors. The set consists of unordered pairs of two-element sets of indices. For $n = 0$ and $n = 1$ the factor $2^{n} - 4$ is read as zero. For $n = 3$ the count is $84$, the number of such pairs in the sedenions.

A product $(e_{a} + s e_{b})(e_{c} + t e_{d})$ with $a \neq b$ and $c \neq d$ can vanish for some signs only if $d = \operatorname{xor}(c, \operatorname{xor}(a, b))$ and the signs of $e_{a}$ and $e_{b}$ agree on the plane of $e_{c}, e_{d}$. By `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement` every set $\{ a, b \}$ has exactly $\nu_{n+1}(a, b)$ partners $\{ c, d \}$. Conjugation reverses products, so the relation is symmetric. No set is its own partner. The number of edges of a finite graph is half the sum of its degrees, and `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.sum_nu` evaluates this sum.

The real case is Theorem 11 of Wilmot, stated there with $N = 2^{n} - 1$ as $N (N - 1)(N - 3) / 2$.

In characteristic two the formula fails for $n = 0$. It gives $0$, but $(e_{0} + e_{1})^{2} = 0$.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_statistics`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_distribution`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_ne_zero_iff`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.sum_nu`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.opposite_half_distribution`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.two_mul_ncard_zero_divisor_pairs`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.zero_divisor_iff`
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank](TwoTermRank.md)
