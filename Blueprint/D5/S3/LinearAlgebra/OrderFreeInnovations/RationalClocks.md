# Invariant sums over the rational numbers

## Abstract

For the dot product on rational spaces of dimension at least four, the sums over innovations that are invariant under rearrangement are described by one free coefficient for each prime number.

Let $K = \mathbb{Q}$, let $B$ be the dot product $x \cdot y$ on $\mathbb{Q}^{n}$, and write $q(x) = x \cdot x$.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

An element of $K$ is called attained if it is nonzero and occurs as an innovation in some list of nonzero vectors. The set of attained elements is $S_{o}$.

**Theorem 1.1 (All rational numbers in the unit interval occur).**

$$\forall n \in \mathbb{N}, \quad \forall o \in \mathbb{Q}^{n}, \quad o \neq 0 \implies (S_{o} = \{ t \in \mathbb{Q} \mid 0 < t \leq 1 \} \iff 5 \leq n)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks.attained_dotProduct_rational` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In dimension four $1 / t - 1$ has to be a sum of three rational squares, and $7$ is not such a sum, so $1 / 8$ does not occur. It does not occur in lower dimensions either, because $\mathbb{Q}^{n}$ is contained in $\mathbb{Q}^{4}$ for $n \leq 4$.

For $n \geq 5$ a reflection moves the seed into a copy of $\mathbb{Q}^{4}$ that is orthogonal to a unit vector $e$. Let $0 < t < 1$. The task is to find orthogonal vectors $w$ and $r$ in suitable positions with $q(w) / q(r) = 1 / t - 1$. By the three-square theorem of Legendre there is a rational $z \neq 0$ such that a prescribed positive number times $z^{2} + d$ is a sum of three squares, where $d > 0$ is given. The integers that are not sums of three squares are those of the form $4^{a}(8 b + 7)$. After clearing denominators, a check modulo $8$ shows that one of the choices $z = 1, 2, 3, 4$ avoids them.

**Theorem 1.2 (One coefficient for each prime).**

$$\forall n \geq 4, \quad \forall o \in \mathbb{Q}^{n}, \quad o \neq 0 \implies \forall f : \mathbb{Q} \to A, \quad ((\forall L, M \in \operatorname{List}(\mathbb{Q}^{n}), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff \exists! c : \mathcal{P} \to A, \quad \forall t \in S_{o}, \quad f(t) = f(1) + \sum_{p \in \mathcal{P}} v_{p}(t) c_{p}) \land (\forall c : \mathcal{P} \to A, \quad (\forall t \in S_{o}, \quad f(t) = f(1) + \sum_{p \in \mathcal{P}} v_{p}(t) c_{p}) \implies \forall L \in \operatorname{List}(\mathbb{Q}^{n}), \quad \operatorname{I}(o, L) \implies T_{f}(L) = \lvert L \rvert f(1) + \sum_{p \in \mathcal{P}} v_{p}(D_{o}(L)) c_{p}) \quad (\mathcal{P} = \{ p \in \mathbb{N} \mid p \operatorname{prime} \})$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks.rational_orderFree_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $v_{p}(t)$ is the exponent of the prime $p$ in the rational number $t$. Only finitely many terms of each sum are nonzero. The coefficients $c_{p}$ can be prescribed freely, since the last formula defines an invariant sum for any choice. For the logarithm the coefficients are $c_{p} = \log p$. There is no regularity condition on $f$.

The condition $n \geq 4$ is needed. On $\mathbb{Q}^{3}$ with the seed $o = (1, 0, 0)$ let $f(t)$ be $1$ if $t \neq 0$ and $v_{3}(t)$ is odd, and $0$ otherwise. Then $T_{f}$ is invariant, but the lists $((1, 1, 1), (1, 1, -1))$ and $((0, 1, 0), (2, 1, 2))$ of length two have the same Gram ratio $4 / 9$ and the sums $2$ and $0$. The last formula would give the same sum for both.

In dimension four every positive rational number is a sum of four squares, by Lagrange's theorem. The result for the dot product in dimension four gives a function on the positive rational numbers that turns products into sums, and such a function is determined by its values at the primes.

For $n \geq 5$ there are more attained innovations. Let $0 < t < 1$. The three-square theorem gives a linked pair $(t, s)$, which means that there are a subspace $U$ containing $o$, a vector $x$ with innovation $t$ against $U$, and a vector $p$ orthogonal to $U$ with innovation $s$ against $U + \mathbb{Q} x$. It can be chosen such that both $s$ and $t s$ are attained in dimension four. For invariant sums the function $\psi = f - f(1)$ satisfies $\psi(t s) = \psi(t) + \psi(s)$. So the values of $\psi$ in dimension four determine $\psi(t)$. This works for every seed.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks.attained_dotProduct_rational`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/RationalClocks.rational_orderFree_iff`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks](FourSquareClocks.md)
- Dependency: [D5/S3/QuadraticForms/LegendreThreeSquares](../../QuadraticForms/LegendreThreeSquares.md)
