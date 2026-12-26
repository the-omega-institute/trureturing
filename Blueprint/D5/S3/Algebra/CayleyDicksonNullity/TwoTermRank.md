# Multiplication by a combination of two basis vectors

## Abstract

Exact nullity of multiplication by a combination of two basis vectors in every Cayley–Dickson algebra over a field of characteristic other than two.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Two indices are independent, written $\operatorname{I}(a, b)$, when they are distinct and both nonzero. The integer $\nu_{n}(a, b)$ is defined by halving. At level zero it is zero. At level $n + 1$ put $h = 2^{n}$ and reduce both indices modulo $h$. If the indices lie in the same half of the interval from $0$ to $2 h - 1$, the value is twice the value of the residues at level $n$. If they lie in opposite halves and the residues are independent, it is $h - 4$ minus twice that value. It is zero in the remaining case.

In the real quaternions and octonions every nonzero element is invertible. From dimension $16$ on there are nonzero elements with a product equal to zero, and the simplest ones are sums of two basis vectors. The theorems below give the dimension of the space annihilated by multiplication by any combination $\alpha e_{a} + \beta e_{b}$. The norm of $e_{a}$ is $N(a) = e_{a} e_{a}^{*}$, a product of the numbers $- g_{t}$.

**Definition 1.1 (The four multiplications by an element).**

$$\forall n \in \mathbb{N}, \quad \forall v \in A_{n}, \quad \forall L : A_{n} \to A_{n} \operatorname{linear}, \quad \operatorname{M}(v, L) \iff L \in \{ x \mapsto v x, \quad x \mapsto x v, \quad x \mapsto v \cdot x, \quad x \mapsto x \cdot v \}$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.IsMulBy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The point denotes the product of the other doubling convention, $(a, b) \cdot (c, d) = (a \cdot c + g_{n} (d \cdot b^{*}), a^{*} \cdot d + c \cdot b)$.

**Theorem 1.2 (Nullity for arbitrary parameters and coefficients).**

$$\forall g : \mathbb{N} \to F, \quad \forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad \forall \alpha, \beta \in F, \quad 2 \neq 0 \operatorname{in} F \land (\forall t < n, \quad g_{t} \neq 0) \land a \neq b \land (\alpha \neq 0 \lor \beta \neq 0) \implies \forall L \in \{ x \mapsto v x, \quad x \mapsto x v, \quad x \mapsto v \cdot x, \quad x \mapsto x \cdot v \}, \quad (\alpha^{2} N(a) = \beta^{2} N(b) \implies \operatorname{dim} \ker L = \nu_{n}(a, b)) \land (\alpha^{2} N(a) = - \beta^{2} N(b) \implies \operatorname{dim} \ker L + \nu_{n}(a, b) = 2^{n-1}) \land (\alpha^{2} N(a) \neq \beta^{2} N(b) \land \alpha^{2} N(a) \neq - \beta^{2} N(b) \implies \operatorname{dim} \ker L = 0) \quad (v = \alpha e_{a} + \beta e_{b})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_two_term` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svetlana Zhilina (2021). *Orthogonality graphs of real Cayley-Dickson algebras. Part II: The subgraph on pairs of basis elements*. DOI: [10.1142/S0218196721500338](https://doi.org/10.1142/S0218196721500338). URL: <https://arxiv.org/abs/2608.28163>.

*Commentary.*

The map $L$ is left or right multiplication by $v$, for either of the two doubling conventions. The answer depends on the field and on the parameters only through the comparison of the two scaled norms.

For left multiplication, the equation $v x = 0$ couples the coordinate of $x$ at $k$ with the coordinate at $\operatorname{xor}(k, \operatorname{xor}(a, b))$. This is a linear system coupled in pairs. The determinant of a pair vanishes exactly when $\alpha^{2} N(a)$ equals $\beta^{2} N(b)$ up to the sign which compares four structure signs, and `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement` counts the pairs with each sign. Conjugation exchanges left and right multiplication and changes $v$ only by signs of its two terms. The isomorphism in `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.exists_doubling_equiv` transfers the result to the other product.

The hypothesis on the characteristic cannot be dropped. In characteristic two equal and opposite scaled norms are the same condition, while the two stated nullities differ in general.

The parameters must not vanish. For $n = 1$ and $g_{0} = 0$ the element $e_{1}$, with $a = 0$, $b = 1$, $\alpha = 0$ and $\beta = 1$, satisfies $e_{1} e_{1} = 0$, so its nullity is $1$. Both scaled norms are $0$ and $\nu_{1}(0, 1) = 0$.

The indices must be distinct and one coefficient must be nonzero. If $\alpha = \beta = 0$, or if $a = b$ and $\beta = - \alpha$, then $v = 0$ and the kernel is the whole algebra. In both cases the scaled norms are equal, and for $a = b$ the integer $\nu_{n}(a, a)$ is $0$.

**Theorem 1.3 (Nullity in the standard algebras).**

$$\forall F \operatorname{field}, 2 \neq 0 \operatorname{in} F, \quad \forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad \forall s \in \{ 1, -1 \}, \quad a \neq b \implies \operatorname{dim} \{ x \in A_{n} \mid (e_{a} + s e_{b}) x = 0 \} = \nu_{n}(a, b) \land \operatorname{dim} \{ x \in A_{n} \mid x (e_{a} + s e_{b}) = 0 \} = \nu_{n}(a, b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svetlana Zhilina (2021). *Orthogonality graphs of real Cayley-Dickson algebras. Part II: The subgraph on pairs of basis elements*. DOI: [10.1142/S0218196721500338](https://doi.org/10.1142/S0218196721500338). URL: <https://arxiv.org/abs/2608.28163>.

*Commentary.*

All norms are $1$ in the standard algebra, so the first alternative of the general theorem applies to both signs.

For $n = 4$ and the element $e_{1} + e_{10}$ the nullity is $8 - 4 - 0 = 4$. The rational cases with one index in each half of the octonions and of the sedenions are `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank` and `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank`. For opposite halves at an arbitrary level, `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank` expresses the rational rank through a number of nonzero determinants and leaves that number in this form. The present theorem gives its value and covers pairs in the same half and other fields.

Over the real numbers, Zhilina describes recursively which sums and differences of two basis vectors annihilate a given one. The number of these partners, counted up to sign, equals the nullity here. The paper states no closed formula and no rank.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.exists_doubling_equiv`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.IsMulBy`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_two_term`
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder](DoublingOrder.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks](InvolutionBlocks.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns](PlaneSigns.md)
