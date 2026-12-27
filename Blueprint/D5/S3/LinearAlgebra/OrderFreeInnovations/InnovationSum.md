# The sum of the innovations

## Abstract

Sharp bounds for the sum of the innovations of a list of vectors in terms of their product, and the exact set of values of the sum.

Let $V$ be a vector space over an ordered field $K$ with a symmetric bilinear form $B$ such that $q(x) = B(x, x)$ is positive for every $x \neq 0$.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

The product of the innovations is the Gram ratio $D_{o}(L)$ and does not depend on the order of the list. The sum $T(L) = t_{1} + ... + t_{n}$ does depend on it. The results below determine how much it can vary when the length and the Gram ratio are given.

**Theorem 1.1 (Sum and product of numbers).**

$$\forall K \operatorname{ordered} \operatorname{field}, \quad \forall l = (t_{1}, ..., t_{n}) \in \operatorname{List}(K), \quad ((\forall i, \quad 0 \leq t_{i} \leq 1) \implies \sum_{i} t_{i} \leq n - 1 + \prod_{i} t_{i} \land (\sum_{i} t_{i} = n - 1 + \prod_{i} t_{i} \iff \lvert \{ i \mid t_{i} \neq 1 \} \rvert \leq 1)) \land ((\forall i, \quad 0 \leq t_{i}) \implies \prod_{i} t_{i} \leq (\frac{1}{n} \sum_{i} t_{i})^{n} \land (\prod_{i} t_{i} = (\frac{1}{n} \sum_{i} t_{i})^{n} \iff (\forall i, j, \quad t_{i} = t_{j})))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.sum_prod_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Halina Wiśniewska (2025). *Weierstrass functions and a generalization of the additive-multiplicative Weierstrass inequality*. DOI: [10.48550/arXiv.2512.04650](https://doi.org/10.48550/arXiv.2512.04650). URL: <https://arxiv.org/abs/2512.04650>.

*Commentary.*

For $n = 0$ the sum is $0$, the product is $1$, and both sides of the second inequality are $1$. The first inequality is the Weierstrass product inequality. The cited paper states the first inequality for real numbers, without the case of equality. The second inequality is the classical inequality between the arithmetic and the geometric mean. The equality cases and the version for ordered fields are proved here.

The first inequality follows by induction from $s + t \leq 1 + s t$ for $s, t \leq 1$, which is $0 \leq (1 - s)(1 - t)$. The second one is stated without roots, so that it makes sense in every ordered field.

**Theorem 1.2 (Bounds for the sum of the innovations).**

$$K \operatorname{ordered} \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies \forall L = (x_{1}, ..., x_{n}) \in \operatorname{List}(V), \quad T(L) \leq n - 1 + D_{o}(L) \land (T(L) = n - 1 + D_{o}(L) \iff \lvert \{ i \mid t_{i} \neq 1 \} \rvert \leq 1) \land D_{o}(L) \leq (\frac{T(L)}{n})^{n} \land (D_{o}(L) = (\frac{T(L)}{n})^{n} \iff (\forall i, j, \quad t_{i} = t_{j}))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.clock_id_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Halina Wiśniewska (2025). *Weierstrass functions and a generalization of the additive-multiplicative Weierstrass inequality*. DOI: [10.48550/arXiv.2512.04650](https://doi.org/10.48550/arXiv.2512.04650). URL: <https://arxiv.org/abs/2512.04650>.

*Commentary.*

The innovations lie between $0$ and $1$ and their product is $D_{o}(L)$, so the preceding theorem applies. The upper bound is attained when all vectors except one are orthogonal to the previous ones. The lower bound for $T(L)$ is attained when all innovations are equal.

**Theorem 1.3 (Set of values of the sum).**

$$K = \mathbb{R} \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies \forall n \in \mathbb{N}, \quad \forall D, s \in \mathbb{R}, \quad (\exists L \in \operatorname{List}(V), \quad \lvert L \rvert = n \land \operatorname{I}(o, L) \land D_{o}(L) = D \land T(L) = s) \iff n + 1 \leq \operatorname{dim} V \land 0 < D \leq 1 \land n D^{1 / n} \leq s \leq n - 1 + D$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.clock_id_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem lists all triples of length, Gram ratio and sum. For given $n$ and $D$ both bounds are sharp, and every value between them occurs. For $n = 0$ the exponent $1 / n$ is read as zero. The condition on $s$ is then $0 \leq s \leq D - 1$, which leaves only $D = 1$ and $s = 0$. These are the values of the empty list.

Over the real numbers all sequences of numbers in $(0, 1]$ occur as innovations of independent lists. So the values of $T(L)$ are the sums of all sequences of length $n$ in $(0, 1]$ with product $D$. These sequences form a connected set, which contains the constant sequence and a sequence with at most one member different from $1$. The sum therefore takes all values between the two bounds.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.clock_id_bounds`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.clock_id_values`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.sum_prod_bounds`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks](EuclideanClocks.md)
