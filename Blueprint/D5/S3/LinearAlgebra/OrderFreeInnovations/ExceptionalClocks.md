# Invariant sums that are not functions of the Gram ratio

## Abstract

Two families of sums over innovations that are invariant under rearrangement of independent lists but are not determined by the length and the Gram ratio.

Let $K$ be a field, let $V$ be a vector space over $K$, and let $B$ be a symmetric bilinear form on $V$. Write $q(x) = B(x, x)$. The form is called anisotropic if $q(x) \neq 0$ for every $x \neq 0$. An example is the dot product on $K^{n}$ over an ordered field, or a nonzero multiple of it. The space $V$ may have infinite dimension. All theorems below assume that $B$ is anisotropic.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

The basic invariant sums are $T_{f}(L) = \lvert L \rvert f(1) + \psi(D_{o}(L))$, where $\psi$ turns products into sums. They depend only on the length and on the Gram ratio $D_{o}(L)$. The two examples below show that there are others. In both of them $T_{f}(L)$ counts the entries of $L$ with a certain property.

On the space $\mathbb{Q}^{3}$ let $B$ be the dot product $x \cdot y$, and let the seed be $o = (1, 0, 0)$. For a prime $p$, every nonzero rational number is $p^{k} m / n$ with integers $k, m, n$ such that $p$ divides neither $m$ nor $n$. The exponent $k$ is the valuation $v_{p}$ of the number.

**Definition 1.1 (Odd valuation).**

$$\forall p \in \mathbb{N}, \quad \forall t \in \mathbb{Q}, \quad \operatorname{odd}_{p}(t) = \begin{cases} 1 & (t \neq 0 \land v_{p}(t) \operatorname{odd}) \\ 0 & \operatorname{else} \end{cases}$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The function takes the value $0$ at $t = 0$ and $t = 1$.

**Theorem 1.2 (A sum that counts vectors).**

$$\forall p \operatorname{prime}, \quad p \operatorname{mod} 4 = 3 \implies \forall L \in \operatorname{List}(\mathbb{Q}^{3}), \quad \operatorname{I}(o, L) \implies T_{\operatorname{odd}_{p}}(L) = \lvert \{ i \mid v_{p}(x_{i} \cdot x_{i}) \operatorname{odd} \} \rvert \land (\forall M \in \operatorname{List}(\mathbb{Q}^{3}), \quad L \sim M \implies T_{\operatorname{odd}_{p}}(L) = T_{\operatorname{odd}_{p}}(M)) \quad (o = (1, 0, 0), \quad L = (x_{1}, ..., x_{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock_eq_countP` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector orthogonal to $o$ has the form $(0, b, c)$. For a prime $p$ with remainder $3$ modulo $4$, the valuation of $b^{2} + c^{2}$ is always even, because $-1$ is not a square modulo $p$. All residuals are orthogonal to $o$. So the valuation of $t_{i} = q(r_{i}) / q(x_{i})$ is odd exactly if the valuation of $q(x_{i})$ is odd.

**Theorem 1.3 (Two lists with the same Gram ratio).**

$$\operatorname{I}(o, L_{1}) \land \operatorname{I}(o, L_{2}) \land D_{o}(L_{1}) = \frac{4}{9} \land D_{o}(L_{2}) = \frac{4}{9} \land T_{f}(L_{1}) = 2 \land T_{f}(L_{2}) = 0 \land \frac{2}{3} \in S_{o} \land \frac{2}{3} \cdot \frac{2}{3} \in S_{o} \land f(\frac{2}{3} \cdot \frac{2}{3}) - f(1) \neq (f(\frac{2}{3}) - f(1)) + (f(\frac{2}{3}) - f(1)) \quad (f = \operatorname{odd}_{3}, \quad o = (1, 0, 0), \quad L_{1} = ((1, 1, 1), (1, 1, -1)), \quad L_{2} = ((0, 1, 0), (2, 1, 2)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock_three_not_function_of_gramRatio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $S_{o}$ is the set of nonzero numbers that occur as innovations in lists of nonzero vectors. Both lists have length two. The innovations are $2 / 3, 2 / 3$ for the first list and $1, 4 / 9$ for the second one. The valuation at $3$ of $2 / 3$ is $-1$, which is odd, and that of $4 / 9$ is $-2$. So the sum is not a function of the length and the Gram ratio, although it is invariant by the preceding theorem. The last statement says that $f - f(1)$ is not additive on products of attained innovations.

Let $I$ be a set, let $c \in I$, and let $K^{(I)}$ be the space of families $(x_{i})$ of elements of $K$, indexed by $I$, with only finitely many nonzero members. Write $e_{i}$ for the standard basis vectors. For $d \in K$ let $B_{d}$ be the form on $K^{(I)}$ for which $q(x)$ is the square of $x_{c}$ plus $d$ times the sum of the squares of all other members.

**Definition 1.4 (Diagonal form with one distinguished coordinate).**

$$\forall d \in K, \quad \forall c \in I, \quad \forall x, y \in K^{(I)}, \quad B_{d}(x, y) = x_{c} y_{c} + d \sum_{i \in I, i \neq c} x_{i} y_{i}$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.weightedForm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum has only finitely many nonzero terms. If $K$ is an ordered field and $d > 0$, then $q(x) > 0$ for every $x \neq 0$.

**Theorem 1.5 (Signs after a change of the ordering).**

$$\forall K, F \operatorname{ordered} \operatorname{fields}, \quad \forall \sigma : K \to F \operatorname{ring} \operatorname{homomorphism}, \quad \forall d \in K, \quad 0 < d \land \sigma(d) < 0 \implies \forall c \in I, \quad \forall L \in \operatorname{List}(K^{(I)}), \quad \operatorname{I}(e_{c}, L) \implies T_{f}(L) = \lvert \{ i \mid 0 < \sigma(B_{d}(x_{i}, x_{i})) \} \rvert \land (\forall M \in \operatorname{List}(K^{(I)}), \quad L \sim M \implies T_{f}(L) = T_{f}(M)) \quad (f(t) = 1 \operatorname{if} \sigma(t) < 0, \quad f(t) = 0 \operatorname{else}, \quad o = e_{c}, \quad B = B_{d}, \quad L = (x_{1}, ..., x_{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_eq_countP` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map $\sigma$ need not preserve the ordering. For a vector $m$ orthogonal to $e_{c}$ the member $m_{c}$ is zero, so $\sigma(q(m))$ is $\sigma(d)$ times a sum of squares and is negative unless $m = 0$. This applies to all residuals. Hence $\sigma(t_{i})$ is negative exactly if $\sigma(q(x_{i}))$ is positive.

**Theorem 1.6 (Two lists with the same Gram ratio and different counts).**

$$\forall K, F \operatorname{ordered} \operatorname{fields}, \quad \forall \sigma : K \to F \operatorname{ring} \operatorname{homomorphism}, \quad \forall s \in K, \quad s^{2} = 2 \land 0 < s \land \sigma(s) < 0 \implies \forall c, i, j \in I, \quad i \neq c \land j \neq c \land i \neq j \implies a \cdot a = \frac{1}{9 + 4 s} \land \operatorname{I}(e_{c}, L_{1}) \land \operatorname{I}(e_{c}, L_{2}) \land D_{o}(L_{1}) = a \cdot a \land D_{o}(L_{2}) = a \cdot a \land T_{f}(L_{1}) = 2 \land T_{f}(L_{2}) = 0 \land a \in S_{o} \land a \cdot a \in S_{o} \land f(a \cdot a) - f(1) \neq (f(a) - f(1)) + (f(a) - f(1)) \quad (f(t) = 1 \operatorname{if} \sigma(t) < 0, \quad f(t) = 0 \operatorname{else}, \quad o = e_{c}, \quad B = B_{s}, \quad a = \frac{s}{4 + s}, \quad L_{1} = (2 e_{c} + e_{i}, 2 e_{c} + e_{j}), \quad L_{2} = (e_{j}, 2 s e_{c} + e_{i} + 2 s e_{j}))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_not_function_of_gramRatio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The innovations are $a, a$ for the first list and $1, a^{2}$ for the second one. Since $\sigma(s)^{2} = 2$, the number $4 + \sigma(s)$ is positive, so $\sigma(a) < 0$ and $\sigma(a^{2}) > 0$.

**Theorem 1.7 (The real quadratic field of the square root of two).**

$$\forall c, i, j \in I, \quad i \neq c \land j \neq c \land i \neq j \implies \exists s \in K, \quad \exists \sigma : K \to K \operatorname{field} \operatorname{automorphism}, \quad s = \sqrt{2} \land \sigma(s) = -s \land (\forall L \in \operatorname{List}(K^{(I)}), \quad \operatorname{I}(e_{c}, L) \implies T_{f}(L) = \lvert \{ k \mid 0 < \sigma(B_{s}(x_{k}, x_{k})) \} \rvert) \land (\forall L, M \in \operatorname{List}(K^{(I)}), \quad \operatorname{I}(e_{c}, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \land (\exists L, M \in \operatorname{List}(K^{(I)}), \quad \operatorname{I}(e_{c}, L) \land \operatorname{I}(e_{c}, M) \land \lvert L \rvert = 2 \land \lvert M \rvert = 2 \land D_{o}(L) = D_{o}(M) \land T_{f}(L) = 2 \land T_{f}(M) = 0) \land (\exists a \in S_{o}, \quad a \cdot a \in S_{o} \land f(a \cdot a) - f(1) \neq (f(a) - f(1)) + (f(a) - f(1))) \quad (K = \mathbb{Q}(\sqrt{2}), \quad f(t) = 1 \operatorname{if} \sigma(t) < 0, \quad f(t) = 0 \operatorname{else}, \quad o = e_{c}, \quad B = B_{s}, \quad L = (x_{1}, ..., x_{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_sqrt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The field $\mathbb{Q}(\sqrt{2})$ consists of the real numbers $u + v \sqrt{2}$ with rational $u, v$. Its nontrivial automorphism maps $u + v \sqrt{2}$ to $u - v \sqrt{2}$. The index set can be any set with at least three elements, so the example exists in every dimension from three on, including infinite dimension.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock_eq_countP`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.oddClock_three_not_function_of_gramRatio`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_eq_countP`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_not_function_of_gramRatio`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.signClock_sqrt_two`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks.weightedForm`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks](OrderFreeClocks.md)
