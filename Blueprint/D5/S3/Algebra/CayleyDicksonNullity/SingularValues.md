# Singular values of a two-term left multiplication

## Abstract

Singular values and multiplicities of left multiplication by a combination of two basis vectors in the standard real Cayley–Dickson algebras.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Two indices are independent, written $\operatorname{I}(a, b)$, when they are distinct and both nonzero. The integer $\nu_{n}(a, b)$ is defined by halving. At level zero it is zero. At level $n + 1$ put $h = 2^{n}$ and reduce both indices modulo $h$. If the indices lie in the same half of the interval from $0$ to $2 h - 1$, the value is twice the value of the residues at level $n$. If they lie in opposite halves and the residues are independent, it is $h - 4$ minus twice that value. It is zero in the remaining case.

Take $F = \mathbb{R}$ and the standard algebra $A_{n}$, and declare the basis $e_{0}$ to $e_{2^{n}-1}$ orthonormal. In the complex numbers, quaternions and octonions, left multiplication by $x$ stretches all lengths by the length of $x$. From dimension $16$ on, different directions can be stretched differently, and the singular values measure by how much.

**Definition 1.1 (Singular values of left multiplication).**

$$\forall n \in \mathbb{N}, \quad \forall v \in A_{n}, \quad \forall i \in \mathbb{N}, \quad \sigma_{i}(v) = \operatorname{singularValue}_{i}(x \mapsto v x)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/SingularValues.leftSingularValues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numbers $\sigma_{i}(v)$ for $i < 2^{n}$ are the singular values, listed in decreasing order and with multiplicity, of the matrix of $x \mapsto v x$ in the orthonormal basis. They are the square roots of the eigenvalues of the matrix multiplied from the left by its transpose. For $i \geq 2^{n}$ the number $\sigma_{i}(v)$ is zero.

**Theorem 1.2 (The three singular values).**

$$\forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad \forall \alpha, \beta \in \mathbb{R}, \quad a \neq b \implies 2 \nu_{n}(a, b) \leq 2^{n} \land (\forall i < \nu_{n}(a, b), \quad \sigma_{i}(v) = \lvert \alpha \rvert + \lvert \beta \rvert) \land (\forall i, \quad \nu_{n}(a, b) \leq i < 2^{n} - \nu_{n}(a, b) \implies \sigma_{i}(v) = \sqrt{\alpha^{2} + \beta^{2}}) \land (\forall i, \quad 2^{n} - \nu_{n}(a, b) \leq i < 2^{n} \implies \sigma_{i}(v) = \lvert \lvert \alpha \rvert - \lvert \beta \rvert \rvert) \quad (v = \alpha e_{a} + \beta e_{b})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/SingularValues.singularValues_two_term` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest and the smallest value occur $\nu_{n}(a, b)$ times each, and the length $\sqrt{\alpha^{2} + \beta^{2}}$ of the element occurs $2^{n} - 2 \nu_{n}(a, b)$ times. Consequently the element is a zero divisor exactly when $\lvert \alpha \rvert = \lvert \beta \rvert$ and $\nu_{n}(a, b) > 0$, or when it is zero.

Let $L$ be the operator and $L^{*}$ its adjoint. On the plane of $e_{k}$ and $e_{k'}$ with $k' = \operatorname{xor}(k, \operatorname{xor}(a, b))$, the operator $L^{*} L$ has diagonal entries $\alpha^{2} + \beta^{2}$ and an off-diagonal entry that is $2 \alpha \beta$, $- 2 \alpha \beta$ or zero. It is nonzero exactly for the planes counted by `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement`. These planes contribute the eigenvalues $(\lvert \alpha \rvert + \lvert \beta \rvert)^{2}$ and $(\lvert \alpha \rvert - \lvert \beta \rvert)^{2}$ once each.

The indices must be distinct. For $a = b$ and $\alpha = \beta = 1$ the element is $2 e_{a}$, and every singular value is $2$. The formula would give $\sqrt{2}$, since $\nu_{n}(a, a) = 0$.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/SingularValues.leftSingularValues`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/SingularValues.singularValues_two_term`
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks](InvolutionBlocks.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns](PlaneSigns.md)
