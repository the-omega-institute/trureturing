# The dot product in dimensions four and eight

## Abstract

For the dot product in dimensions four and eight, the sums over innovations that are invariant under rearrangement come from functions that turn products of sums of squares into sums.

Let $K$ be an ordered field, let $B$ be the dot product $x \cdot y$ on $K^{n}$, and write $q(x) = x \cdot x$. A sum of squares in an ordered field vanishes only if all squares vanish, so $q(x) \neq 0$ for $x \neq 0$.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

An element of $K$ is called attained if it is nonzero and occurs as an innovation in some list of nonzero vectors. The set of attained elements is $S_{o}$.

**Theorem 1.1 (Attained innovations in dimension four).**

$$\forall K \operatorname{ordered} \operatorname{field}, \quad \forall o \in K^{4}, \quad o \neq 0 \implies S_{o} = \{ t \in K \mid \exists a, b, c \in K, \quad t = \frac{1}{1 + a^{2} + b^{2} + c^{2}} \}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.attained_dotProduct_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set does not depend on the seed. If $x = w + r$ with $w \in U$ and $r$ orthogonal to $U$, then the innovation of $x$ is $1 / (1 + q(w) / q(r))$. In the four-square identity for $q(w) q(r)$ one of the four squares is the square of $w \cdot r = 0$. So $q(w) / q(r) = q(w) q(r) / q(r)^{2}$ is a sum of three squares. Conversely, for given $a, b, c$ multiplication by $o$ in the quaternions produces vectors with this quotient.

**Theorem 1.2 (Invariant sums in dimensions four and eight).**

$$\forall K \operatorname{ordered} \operatorname{field}, \quad \forall n \in \{ 4, 8 \}, \quad \forall o \in K^{n}, \quad o \neq 0 \implies \forall f : K \to A, \quad ((\forall L, M \in \operatorname{List}(K^{n}), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff (\forall x, z \in K^{n}, \quad \operatorname{I}(o, (x, z)) \implies T_{f}((x, z)) = T_{f}((z, x))) \iff (\exists \psi : K \to A, \quad \operatorname{E}(\psi))) \land (\forall \psi : K \to A, \quad \operatorname{E}(\psi) \implies (\forall L \in \operatorname{List}(K^{n}), \quad \operatorname{I}(o, L) \implies T_{f}(L) = \lvert L \rvert f(1) + \psi(D_{o}(L))) \land (\forall \varphi : K \to A, \quad \operatorname{E}(\varphi) \implies \forall x \in K^{n}, \quad x \neq 0 \implies \varphi(x \cdot x) = \psi(x \cdot x))) \quad (\operatorname{E}(\psi) \iff (\forall x, y \in K^{n}, \quad x \neq 0 \land y \neq 0 \implies \psi((x \cdot x)(y \cdot y)) = \psi(x \cdot x) + \psi(y \cdot y)) \land (\forall a \in S_{o}, \quad f(a) = f(1) + \psi(a)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.dotProduct_orderFree_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three conditions in the first part are equivalent. The function $\psi$ turns products of nonzero sums of $n$ squares into sums, and it is unique on these sums of squares. So the invariant sums correspond to a constant $f(1)$ and a homomorphism from the group of nonzero sums of $n$ squares to $A$.

The four-square and eight-square identities give compositions for the dot product. So the theorem is a case of the general theorem for forms with a composition, which also gives the uniqueness of $\psi$.

For $K = \mathbb{Q}$ let $v_{2}(t)$ be the exponent of $2$ in a nonzero rational number $t$. The last theorem gives an invariant sum with nonnegative integers as terms.

**Theorem 1.3 (A sum with nonnegative integer terms).**

$$\forall o \in \mathbb{Q}^{4}, \quad o \neq 0 \implies (\forall t \in S_{o}, \quad 0 \leq f(t)) \land (1 \in S_{o} \land f(1) = 2) \land (\frac{3}{4} \in S_{o} \land f(\frac{3}{4}) = 0) \land (\forall L \in \operatorname{List}(\mathbb{Q}^{4}), \quad \operatorname{I}(o, L) \implies T_{f}(L) = 2 \lvert L \rvert + v_{2}(D_{o}(L))) \quad (f(0) = 0, \quad f(t) = 2 + v_{2}(t) \operatorname{for} t \neq 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.dyadicClock_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right side shows that the sum is invariant under rearrangement of independent lists. The function is not constant on the attained innovations. The point is that $v_{2}(t) \geq -2$ for every attained $t$. Write $1 / t = 1 + a^{2} + b^{2} + c^{2}$ and clear denominators. Four integer squares with sum divisible by $8$ are all even, and dividing by $4$ repeatedly shows that the exponent of $2$ in $1 + a^{2} + b^{2} + c^{2}$ is at most $2$.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.attained_dotProduct_four`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.dotProduct_orderFree_tfae`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.dyadicClock_four`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/CompositionClocks](CompositionClocks.md)
