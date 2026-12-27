# Invariant sums over Euclidean fields

## Abstract

Over a field such as the real numbers and in dimension at least three, the sums over innovations that are invariant under rearrangement of independent lists are exactly those given by characters of the positive elements.

Let $K$ be a field, let $V$ be a vector space over $K$, and let $B$ be a symmetric bilinear form on $V$. Write $q(x) = B(x, x)$. The form is called anisotropic if $q(x) \neq 0$ for every $x \neq 0$. An example is the dot product on $K^{n}$ over an ordered field, or a nonzero multiple of it. The space $V$ may have infinite dimension. All theorems below assume that $B$ is anisotropic.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

Suppose that $K$ is an ordered field in which every nonnegative element is a square, for example the field of real numbers. Let $q(x) > 0$ for every $x \neq 0$. Then every one-dimensional subspace contains a vector with $q(x) = 1$, and lists of vectors can be constructed from orthonormal ones. The sign of $q$ is a normalisation. Over such a field an anisotropic form takes only positive or only negative values at nonzero vectors, and $B$ and $-B$ have the same innovations.

The condition on the field is needed. For the dot product on $\mathbb{Q}^{3}$ the number $1 / 8$ is not an innovation, since $7$ is not a sum of three rational squares. So the value $f(1 / 8)$ has no influence on the sums there. The condition $3 \leq \operatorname{dim} V$ in the last three theorems is needed as well. In dimension two there are no linked pairs, and an independent list has at most one vector. Then every function $f$ gives an invariant sum, also $f(t) = t$, for which $f - f(1)$ does not turn products into sums.

**Theorem 1.1 (Every sequence of innovations occurs).**

$$K \operatorname{ordered}, \quad (\forall a \in K, \quad 0 \leq a \implies a \operatorname{square}) \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies (\forall c = (c_{1}, ..., c_{n}) \in \operatorname{List}(K), \quad (\exists L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land t_{K o}(L) = c) \iff n + 1 \leq \operatorname{dim} V \land (\forall t \in c, \quad 0 < t \leq 1)) \land (S_{o} = \{ a \in K \mid 0 < a \leq 1 \} \iff 2 \leq \operatorname{dim} V)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.exists_innovations_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $t_{K o}(L) = (t_{1}, ..., t_{n})$ is the list of the innovations of $L$, and $S_{o}$ is the set of all nonzero elements that occur as an innovation in some list of nonzero vectors. The dimension may be infinite. The bound on the length is necessary, because $L$ and $o$ together are $n + 1$ independent vectors.

Choose an orthonormal sequence $b_{0}, b_{1}, ..., b_{n}$ with $b_{0}$ a multiple of $o$, and put $x_{i} = \alpha_{i} b_{0} + \beta_{i} b_{i}$, where the squares of $\alpha_{i}$ and $\beta_{i}$ are $1 - c_{i}$ and $c_{i}$. The residual of $x_{i}$ is $\beta_{i} b_{i}$, so its innovation is $c_{i}$. The innovations are therefore independent coordinates of a list.

**Theorem 1.2 (All pairs are linked).**

$$K \operatorname{ordered}, \quad (\forall a \in K, \quad 0 \leq a \implies a \operatorname{square}) \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies 3 \leq \operatorname{dim} V \implies \forall a, s \in K, \quad \operatorname{Lk}_{o}(a, s) \iff (0 < a \leq 1 \land 0 < s \leq 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.linked_iff_mem_Ioc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The relation $\operatorname{Lk}_{o}(a, s)$ means that there are a subspace $U$ of finite dimension with $o \in U$, a vector $x$ outside $U$, and a vector $p$ orthogonal to $U$ and outside $U + K x$, such that $a = t(x \mid U)$ and $s = t(p \mid U + K x)$. It is the relation on which an invariant sum has to satisfy a functional equation. Three dimensions suffice. Let $U$ be the line of $o$ and choose $x$ in the plane of $b_{0}, b_{1}$ and $p$ in the plane of $b_{1}, b_{2}$.

**Theorem 1.3 (Invariant sums are given by characters).**

$$K \operatorname{ordered}, \quad (\forall a \in K, \quad 0 \leq a \implies a \operatorname{square}) \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies 3 \leq \operatorname{dim} V \implies \forall f : K \to A, \quad ((\forall L, M \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff \exists! \psi : P \to A \operatorname{homomorphism}, \quad \forall t \in P, \quad t \leq 1 \implies f(t) = f(1) + \psi(t)) \land (\forall \psi : P \to A \operatorname{homomorphism}, \quad (\forall t \in P, \quad t \leq 1 \implies f(t) = f(1) + \psi(t)) \implies \forall L \in \operatorname{List}(V), \quad 0 < D_{o}(L) \implies T_{f}(L) = \lvert L \rvert f(1) + \psi(D_{o}(L))) \quad (P = \{ a \in K \mid 0 < a \})$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.euclidean_orderFree_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set $P$ is a group under multiplication, and a homomorphism satisfies $\psi(a b) = \psi(a) + \psi(b)$. The condition $0 < D_{o}(L)$ means that $L$ is independent from $o$. So over these fields an invariant sum is determined by the length and the Gram ratio, and there are no exceptional sums as over smaller fields.

Since all pairs of elements of the interval from $0$ to $1$ are linked, the invariance of $T_{f}$ is equivalent to $\psi(a s) = \psi(a) + \psi(s)$ for $\psi = f - f(1)$ on this interval. Such a function extends in exactly one way to $P$ by $\psi(1 / a) = - \psi(a)$. The formula for $T_{f}(L)$ follows because the product of the innovations is $D_{o}(L)$. No continuity is assumed, so $\psi$ can be irregular.

**Theorem 1.4 (Measurable functions on the real numbers).**

$$K = \mathbb{R} \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies 3 \leq \operatorname{dim} V \implies \forall f : \mathbb{R} \to \mathbb{R}, \quad f \operatorname{measurable} \operatorname{on} (0, 1] \implies ((\forall L, M \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff (\exists c \in \mathbb{R}, \quad \forall t \in (0, 1], \quad f(t) = f(1) + c \log t)) \land (\forall c \in \mathbb{R}, \quad (\forall t \in (0, 1], \quad f(t) = f(1) + c \log t) \implies \forall L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \implies T_{f}(L) = \lvert L \rvert f(1) + c \log D_{o}(L))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.real_orderFree_iff_log` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stefan Banach (1920). *Sur l'équation fonctionnelle f(x+y)=f(x)+f(y)*. DOI: [10.4064/fm-1-1-123-124](https://doi.org/10.4064/fm-1-1-123-124). URL: <https://doi.org/10.4064/fm-1-1-123-124>.

*Commentary.*

Measurable refers to Lebesgue measure and allows changes on a set of measure zero. Every function that is monotone on the interval is measurable there, so the theorem covers all monotone functions. Without measurability there are more choices, because by the axiom of choice there are additive functions on the real numbers that are not linear. Up to the constant $f(1)$ and a factor, the logarithm of the innovation is the only measurable choice. Its sum is the logarithm of the Gram ratio.

By the preceding theorem $f(t) - f(1) = \psi(t)$ on the interval, so $u \mapsto \psi(e^{u})$ is a measurable additive function on the real numbers. Banach and Sierpiński proved in 1920 that such a function is continuous, hence linear.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.euclidean_orderFree_iff`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.exists_innovations_eq_iff`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.linked_iff_mem_Ioc`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.real_orderFree_iff_log`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks](OrderFreeClocks.md)
