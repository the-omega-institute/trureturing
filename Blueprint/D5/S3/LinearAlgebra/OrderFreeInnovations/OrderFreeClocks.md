# Sums over innovations that do not depend on the order

## Abstract

Sums of a function over the innovations of a list of vectors, and the exact condition under which such a sum is invariant under rearrangement.

Let $K$ be a field, let $V$ be a vector space over $K$, and let $B$ be a symmetric bilinear form on $V$. Write $q(x) = B(x, x)$. The form is called anisotropic if $q(x) \neq 0$ for every $x \neq 0$. An example is the dot product on $K^{n}$ over an ordered field, or a nonzero multiple of it. The space $V$ may have infinite dimension. All theorems below assume that $B$ is anisotropic.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

**Definition 1.1 (Sum over the innovations).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall o \in V, \quad \forall f : K \to A, \quad \forall L \in \operatorname{List}(V), \quad T_{f}(L) = \sum_{t \in t_{K o}(L)} f(t)$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum runs over the list $t_{K o}(L) = (t_{1}, ..., t_{n})$ of the innovations, with repetitions.

**Definition 1.2 (Span of a list).**

$$\forall o \in V, \quad \forall L = (x_{1}, ..., x_{n}) \in \operatorname{List}(V), \quad W_{o}(L) = \langle o, x_{1}, ..., x_{n} \rangle$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.core` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The span does not depend on the order of the list.

**Definition 1.3 (Attained innovations).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall o \in V, \quad S_{o} = \{ a \in K \mid a \neq 0 \land (\exists L \in \operatorname{List}(V), \quad (\forall x \in L, \quad x \neq 0) \land a \in t_{K o}(L)) \}$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.attained` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Only the values of $f$ on $S_{o}$ and at zero matter for the sums $T_{f}(L)$ over lists of nonzero vectors.

**Definition 1.4 (Linked pairs).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall o \in V, \quad \forall a, s \in K, \quad \operatorname{Lk}_{o}(a, s) \iff \exists U \subseteq V \operatorname{subspace} \operatorname{of} \operatorname{finite} \operatorname{dimension}, \quad \exists x, p \in V, \quad o \in U \land \neg (x \in U) \land (\forall u \in U, \quad B(u, p) = 0) \land \neg (p \in U + K x) \land a = t(x \mid U) \land s = t(p \mid U + K x)$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.Linked` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two vectors are added to $U$, first $x$ and then a vector $p$ that is orthogonal to $U$. The pair consists of their innovations. In the other order $p$ has the innovation $1$, and by the exchange identity $x$ has the innovation $a s$.

**Theorem 1.5 (Descriptions of the attained innovations).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad o \neq 0 \implies S_{o} = \{ a \mid \exists L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land a \in t_{K o}(L) \} \land S_{o} = \{ a \mid \exists U \subseteq V \operatorname{subspace} \operatorname{of} \operatorname{finite} \operatorname{dimension}, \quad \exists x \in V, \quad o \in U \land \neg (x \in U) \land a = t(x \mid U) \} \land (\forall a, s \in K, \quad \operatorname{Lk}_{o}(a, s) \implies a \in S_{o} \land s \in S_{o} \land a s \in S_{o}) \land (1 \in S_{o} \iff 2 \leq \operatorname{dim} V) \land (S_{o} \neq \emptyset \iff 2 \leq \operatorname{dim} V)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.attained_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entries of a list that lie in the span of the earlier ones have innovation zero, and removing them does not change the other innovations. This gives the first equality. The second one is a restatement with a basis of $U$ that starts with $o$. For a linked pair the product $a s$ is the innovation of $x$ against $U + K p$. In dimension one every vector lies on the line of $o$, so nothing is attained. In dimension at least two there is a nonzero vector orthogonal to $o$, and it has the innovation $1$.

**Theorem 1.6 (Invariance on all lists).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad o \neq 0 \implies \forall f : K \to A, \quad ((\forall L, M \in \operatorname{List}(V), \quad (\forall x \in L, \quad x \neq 0) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff (\forall Y \in \operatorname{List}(V), \quad \forall x, z \in V, \quad (\forall v \in (Y, x, z), \quad v \neq 0) \implies T_{f}((Y, x, z)) = T_{f}((Y, z, x))) \iff (\forall L, M \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land \operatorname{I}(o, M) \land W_{o}(L) = W_{o}(M) \implies T_{f}(L) = T_{f}(M)) \iff (\forall a \in S_{o}, \quad f(a) = f(1)) \iff (\forall L \in \operatorname{List}(V), \quad T_{f}(L) = \lvert L \rvert f(0) + (\operatorname{dim} W_{o}(L) - 1) (f(1) - f(0))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_orderFree_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All five statements are equivalent. If dependent lists are allowed, the only invariant sums are the trivial ones, which depend on the length of the list and on the dimension of its span. If $f(0) = 0$, then $T_{f}(L)$ is $f(1)$ times the number of vectors that are not in the span of $o$ and the earlier vectors. The second statement concerns only the exchange of the last two entries of a list $Y$ followed by $x$ and $z$. The third one does not mention rearrangements.

Let $a = t(x \mid U)$ be attained, with $x$ outside $U$, and let $r$ be the residual of $x$ against $U$. Take a list $Y$ that spans $U$ together with $o$. In the order $x, r$ the last two innovations are $a$ and $0$, since $r$ lies in $U + K x$. In the order $r, x$ they are $1$ and $0$. So the second statement forces $f(a) = f(1)$. A similar comparison of the lists $(Y, x)$ and $(Y, r)$, which have the same span, shows that the third statement has the same consequence.

**Theorem 1.7 (Invariance on independent lists).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad o \neq 0 \implies \forall f : K \to A, \quad ((\forall L, M \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff (\forall Y \in \operatorname{List}(V), \quad \forall x, z \in V, \quad \operatorname{I}(o, (Y, x, z)) \implies T_{f}((Y, x, z)) = T_{f}((Y, z, x))) \iff (\forall a, s \in K, \quad \operatorname{Lk}_{o}(a, s) \implies f(a s) - f(1) = (f(a) - f(1)) + (f(s) - f(1)))) \land (\forall L \in \operatorname{List}(V), \quad T_{f}(L) = \lvert L \rvert f(1) + \sum_{t \in t_{K o}(L)} (f(t) - f(1)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_admissible_orderFree_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On independent lists there are more invariant sums. The condition is a functional equation for $\psi = f - f(1)$, namely $\psi(a s) = \psi(a) + \psi(s)$, but only for linked pairs. If $\psi$ is the restriction of a homomorphism from the multiplicative group, then $T_{f}(L)$ is $\lvert L \rvert f(1) + \psi(D_{o}(L))$. The equation on linked pairs alone does not imply this in general.

For the main step let $x, z$ be two vectors and $U$ the span of $o$ and the earlier entries. Replace $z$ by its residual $p$ against $U$, which changes the innovations of $x$ and $z$ in a controlled way. By the exchange identity the innovations are $a$ and $b s$ in one order and $b$ and $a s$ in the other, where $b = t(z \mid U)$ and $s = t(p \mid U + K x)$. The pairs $(a, s)$ and $(b, s)$ are both linked. The functional equation makes the two sums equal, and the choice $z = p$, for which $b = 1$, gives the converse. The last formula is a regrouping of the sum and holds without any condition on $f$.

**Theorem 1.8 (Homomorphisms give invariant sums).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad \forall f : K \to A, \quad \forall G \subseteq K^{*} \operatorname{subgroup}, \quad \forall \psi : G \to A, \quad (\forall g, h \in G, \quad \psi(g h) = \psi(g) + \psi(h)) \land S_{o} \subseteq G \land (\forall a \in S_{o}, \quad f(a) - f(1) = \psi(a)) \implies \forall L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \implies D_{o}(L) \in G \land T_{f}(L) = \lvert L \rvert f(1) + \psi(D_{o}(L))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_eq_of_hom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $K^{*}$ is the group of nonzero elements of $K$. The product formula turns the sum of the values $\psi(t_{i})$ into the value of $\psi$ at the Gram ratio. An example with $K$ the real numbers is $f(t) = \log t$, for which $T_{f}(L)$ is the logarithm of the Gram ratio.

**Theorem 1.9 (Sums that see only the class of each vector).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad \forall E \operatorname{abelian} \operatorname{group}, \quad \forall \varepsilon : K \to E, \quad \forall e \in E, \quad \forall \varphi : E \to A, \quad \forall f : K \to A, \quad (\forall a, b \in K, \quad a \neq 0 \land b \neq 0 \implies \varepsilon(a b) = \varepsilon(a) + \varepsilon(b)) \land (\forall m \in V, \quad m \neq 0 \land B(o, m) = 0 \implies \varepsilon(B(m, m)) = e) \land (\forall t \in K, \quad t \neq 0 \implies f(t) = \varphi(\varepsilon(t))) \implies \forall L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \implies T_{f}(L) = \sum_{x \in L} \varphi(e - \varepsilon(B(x, x))) \land (\forall M \in \operatorname{List}(V), \quad L \sim M \implies T_{f}(L) = T_{f}(M))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_eq_sum_of_constant_on_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Residuals of vectors against a subspace containing $o$ are orthogonal to $o$. If $\varepsilon$ has the same value $e$ on the values of $q$ at all these vectors, then $\varepsilon(t_{i}) = e - \varepsilon(q(x_{i}))$. So the $i$-th term depends only on the vector $x_{i}$ and not on its position. The function $\varphi$ is arbitrary. This produces invariant sums that are not functions of the Gram ratio.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.Linked`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.attained`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.attained_eq`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_admissible_orderFree_tfae`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_eq_of_hom`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_eq_sum_of_constant_on_orthogonal`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.clock_orderFree_tfae`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks.core`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct](InnovationProduct.md)
