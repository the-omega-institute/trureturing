# Invariant sums for forms that permit composition

## Abstract

For quadratic forms with a bilinear product that multiplies their values, a sum over innovations that is invariant under rearrangement is determined by the length and the Gram ratio.

Let $K$ be a field, let $V$ be a vector space over $K$, and let $B$ be a symmetric bilinear form on $V$. Write $q(x) = B(x, x)$. The form is called anisotropic if $q(x) \neq 0$ for every $x \neq 0$. An example is the dot product on $K^{n}$ over an ordered field, or a nonzero multiple of it. All theorems below assume that $B$ is anisotropic.

A bilinear product $\mu$ on $V$ with $q(\mu(x, y)) = q(x) q(y)$ is called a composition for $q$. Examples are the multiplications of quaternion and octonion algebras, where $q$ is the norm. The norm is anisotropic if the algebra has no zero divisors. The four-square and eight-square identities give compositions for the dot product on $K^{4}$ and $K^{8}$.

For a subspace $U$ of finite dimension, every vector $x$ is a sum of a vector of $U$ and a vector $\operatorname{res}_{U}(x)$ orthogonal to $U$. The innovation of $x$ against $U$ is $t(x \mid U) = q(\operatorname{res}_{U}(x)) / q(x)$, and it is zero for $x = 0$. For the dot product on a real space it is the square of the sine of the angle between $x$ and $U$. It measures which part of $x$ is new when $U$ is known.

Fix a nonzero vector $o$, the seed. A list $L = (x_{1}, ..., x_{n})$ of vectors has the innovations $t_{i} = t(x_{i} \mid \langle o, x_{1}, ..., x_{i-1} \rangle)$, where the angle brackets denote the span. The list is called independent from $o$, written $\operatorname{I}(o, L)$, if $o, x_{1}, ..., x_{n}$ are linearly independent. Its Gram ratio $D_{o}(L)$ is the determinant of the matrix of all products $B(v, w)$ with $v, w$ in the list $o, x_{1}, ..., x_{n}$, divided by $q(o) q(x_{1}) ... q(x_{n})$. It does not depend on the order of the list.

Let $A$ be an abelian group, written additively, and let $f$ be a function from $K$ to $A$. The sum $T_{f}(L) = f(t_{1}) + ... + f(t_{n})$ usually depends on the order of the list, because each innovation does. Write $L \sim M$ if $M$ is a rearrangement of $L$, and $\lvert L \rvert$ for the length of $L$. The question is for which functions $f$ the sum is the same for all rearrangements.

An element of $K$ is called attained if it is nonzero and occurs as an innovation in some list of nonzero vectors. The set of attained elements is $S_{o}$.

**Theorem 1.1 (Exchanging two vectors decides).**

$$2 \neq 0 \operatorname{in} K \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad 3 \leq \operatorname{dim} V < \infty \implies \forall \mu : V \times V \to V \operatorname{bilinear}, \quad (\forall x, y \in V, \quad q(\mu(x, y)) = q(x) q(y)) \implies \forall o \in V, \quad o \neq 0 \implies \forall f : K \to A, \quad ((\forall L, M \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \land L \sim M \implies T_{f}(L) = T_{f}(M)) \iff (\forall x, z \in V, \quad \operatorname{I}(o, (x, z)) \implies T_{f}((x, z)) = T_{f}((z, x))) \iff (\exists \psi : K \to A, \quad \operatorname{C}(\psi) \land (\forall a \in S_{o}, \quad f(a) = f(1) + \psi(a)))) \land (\forall \psi : K \to A, \quad \operatorname{C}(\psi) \land (\forall a \in S_{o}, \quad f(a) = f(1) + \psi(a)) \implies (\forall L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \implies T_{f}(L) = \lvert L \rvert f(1) + \psi(D_{o}(L))) \land (\forall \varphi : K \to A, \quad \operatorname{C}(\varphi) \land (\forall a \in S_{o}, \quad f(a) = f(1) + \varphi(a)) \implies \forall x \in V, \quad x \neq 0 \implies \varphi(q(x)) = \psi(q(x)))) \quad (\operatorname{C}(\psi) \iff \forall x, y \in V, \quad x \neq 0 \land y \neq 0 \implies \psi(q(x) q(y)) = \psi(q(x)) + \psi(q(y)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/CompositionClocks.composition_orderFree_tfae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three conditions in the first part are equivalent for every seed and every function $f$. It is enough to test lists of two vectors. The condition $\operatorname{C}(\psi)$ says that $\psi$ turns products of nonzero values of $q$ into sums. The function $\psi$ is unique on the nonzero values of $q$, and only these values matter. The field may have any characteristic other than two. It is automatically infinite, because a quadratic form in three variables over a finite field has a nontrivial zero.

For independent vectors $y, z$ put $c(y, z) = f(t(y \mid K(y - z))) - f(t(z \mid K(y - z)))$. The exchange identity for lists of two vectors, applied to the seed $o$, gives a relation between three such differences. Left multiplication by a fixed vector multiplies $q$ by a constant and does not change innovations. With a suitable fixed vector it moves $o$ to any given nonzero vector. Hence $c(y, z) + c(z, w) = c(y, w)$ for any three independent vectors, and $c(y, z) = h(y) - h(z)$ for a function $h$.

If $q(y) = q(z)$, then the two innovations in $c(y, z)$ are equal, so $h(y)$ depends only on $q(y)$. Multiplication on the other side shows that $h(\mu(y, x)) - h(y)$ does not depend on $y$. So $h$ turns products of values of $q$ into sums, up to a constant, and $\psi$ is this function. Conversely, a function with the property $\operatorname{C}(\psi)$ gives an invariant sum, because the attained innovations are nonzero values of $q$.

For the uniqueness let $\delta(x)$ be the difference of two such functions at $q(x)$. A vector outside a subspace that contains $o$ and its residual have the same value of $\delta$, because the quotient of their values of $q$ is attained. It follows that $\delta$ is constant on the vectors outside the line of $o$. For every $x \neq 0$ there is a vector $y$ such that $y$ and $\mu(x, y)$ lie outside this line. Then $\delta(\mu(x, y)) = \delta(x) + \delta(y)$ gives $\delta(x) = 0$.

The condition $3 \leq \operatorname{dim} V$ is needed. In dimension two an independent list has at most one vector, so every function gives an invariant sum. The dot product on $\mathbb{R}^{2}$ has a composition, the multiplication of complex numbers, and $f(t) = t$ is a counterexample there, since $f - f(1)$ does not turn products of numbers in $(0, 1]$ into sums.

The other two conditions are used in the proof, and the cases without them are not treated here. Finite dimension makes the multiplication by a nonzero vector bijective. There are compositions in infinite dimension. An injective map from the pairs of vectors of an orthonormal basis to the basis defines one for the dot product. The condition $2 \neq 0$ is used to show that multiplication by a fixed vector multiplies not only $q$ but also $B$ by a constant, and to find a second vector with the same value of $q$.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/CompositionClocks.composition_orderFree_tfae`
- Dependency: [D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks](OrderFreeClocks.md)
