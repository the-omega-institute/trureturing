# Relative lengths of residuals and Gram determinants

## Abstract

The part of a vector that is orthogonal to a subspace, its relative length, and the product of these relative lengths along a list of vectors.

Let $K$ be a field, let $V$ be a vector space over $K$, and let $B$ be a symmetric bilinear form on $V$. Write $q(x) = B(x, x)$. The form is called anisotropic if $q(x) \neq 0$ for every $x \neq 0$. An example is the dot product on $K^{n}$ over an ordered field, or a nonzero multiple of it. The space $V$ may have infinite dimension. All theorems below assume that $B$ is anisotropic.

**Definition 1.1 (Residual of a vector).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall U \subseteq V \operatorname{subspace}, \quad \forall x, r \in V, \quad \operatorname{R}_{U}(x, r) \iff x - r \in U \land (\forall u \in U, \quad B(u, r) = 0)$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.IsResidual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

So $x$ is the sum of a vector of $U$ and the vector $r$, which is orthogonal to $U$.

**Definition 1.2 (The residual as a function).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall U \subseteq V \operatorname{subspace}, \quad \forall x \in V, \quad ((\exists r \in V, \quad \operatorname{R}_{U}(x, r)) \implies \operatorname{R}_{U}(x, \operatorname{res}_{U}(x))) \land (\neg (\exists r \in V, \quad \operatorname{R}_{U}(x, r)) \implies \operatorname{res}_{U}(x) = 0)$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.residual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If there are residuals, $\operatorname{res}_{U}(x)$ is one of them. The first theorem shows that there is exactly one if $B$ is symmetric and anisotropic and $U$ has finite dimension.

**Definition 1.3 (Innovation of a vector).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall U \subseteq V \operatorname{subspace}, \quad \forall x \in V, \quad t(x \mid U) = \frac{B(\operatorname{res}_{U}(x), \operatorname{res}_{U}(x))}{B(x, x)}$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Division by zero gives zero, so $t(0 \mid U) = 0$. For the dot product on a real space, $t(x \mid U)$ is the square of the sine of the angle between $x$ and $U$. The value does not change if $x$ is multiplied by a nonzero element of $K$.

**Definition 1.4 (Innovations of a list).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall U \subseteq V \operatorname{subspace}, \quad t_{U}(()) = () \land (\forall x \in V, \quad \forall L \in \operatorname{List}(V), \quad t_{U}((x, L)) = (t(x \mid U), t_{U + K x}(L)))$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovations` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $()$ is the empty list and $(x, L)$ is the list with first entry $x$ followed by $L$. Each vector is compared with the span of $U$ and all earlier vectors.

**Definition 1.5 (Independent lists).**

$$\forall o \in V, \quad \forall L \in \operatorname{List}(V), \quad \operatorname{I}(o, L) \iff (o, L) \operatorname{is} \operatorname{linearly} \operatorname{independent}$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Independence refers to the list $o, x_{1}, ..., x_{n}$, so a repeated entry makes it dependent.

**Definition 1.6 (Gram ratio).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \quad \forall o \in V, \quad \forall L = (x_{1}, ..., x_{n}) \in \operatorname{List}(V), \quad D_{o}(L) = \frac{\operatorname{det} (B(x_{i}, x_{j}))_{0 \leq i, j \leq n}}{B(x_{0}, x_{0}) B(x_{1}, x_{1}) ... B(x_{n}, x_{n})} \quad (x_{0} = o)$$

*Formalization.* `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.gramRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the dot product on a real space the determinant is the square of the volume of the parallelepiped spanned by $o, x_{1}, ..., x_{n}$, and the denominator is the square of the product of the lengths of its edges.

**Theorem 1.7 (Existence and uniqueness of the residual).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall U \subseteq V \operatorname{subspace} \operatorname{of} \operatorname{finite} \operatorname{dimension}, \quad \forall x, r \in V, \quad \operatorname{R}_{U}(x, r) \iff r = \operatorname{res}_{U}(x)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.isResidual_iff_eq_residual` (`✓ std3`). ∎

*Citation.* F. R. Gantmacher (1959). *The Theory of Matrices, Volume I*. URL: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=131>.

*Commentary.*

The restriction of $B$ to $U$ is anisotropic and therefore nondegenerate, so $U$ and its orthogonal complement together span $V$. Two residuals of the same vector differ by a vector of $U$ that is orthogonal to $U$, which must be zero. For the dot product on a real or complex space this is the usual orthogonal projection.

**Theorem 1.8 (Values of one innovation).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall U \subseteq V \operatorname{subspace} \operatorname{of} \operatorname{finite} \operatorname{dimension}, \quad (\forall x \in V, \quad t(x \mid U) = 0 \iff x \in U) \land (\forall x \in V, \quad x \neq 0 \implies (t(x \mid U) = 1 \iff (\forall u \in U, \quad B(u, x) = 0))) \land (\forall u \in U, \quad \forall r \in V, \quad (\forall v \in U, \quad B(v, r) = 0) \implies t(u + r \mid U) = \frac{B(r, r)}{B(u, u) + B(r, r)})$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The innovation vanishes if nothing in $x$ is new, and it is $1$ if $x$ is orthogonal to $U$. The last formula computes all values, because every vector has the form $u + r$. It is the definition together with the Pythagorean identity $q(u + r) = q(u) + q(r)$.

**Theorem 1.9 (Exchange of two vectors).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall U \subseteq V \operatorname{subspace} \operatorname{of} \operatorname{finite} \operatorname{dimension}, \quad \forall p \in V, \quad p \neq 0 \land (\forall u \in U, \quad B(u, p) = 0) \implies \forall x \in V, \quad t(x \mid U + K p) = t(x \mid U) \cdot t(p \mid U + K x)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding a direction $p$ to the known subspace multiplies the innovation of $x$ by a factor. This factor is the innovation of $p$ after $x$ has been added. If $x$ is also nonzero and orthogonal to $U$, then $t(x \mid U) = 1$ and the identity says that the two innovations are equal.

Let $r$ be the residual of $x$ against $U$. If $r = 0$, both sides vanish. Otherwise the residual of $x$ against $U + K p$ is $r - (B(r, p) / q(p)) p$, whose value under $q$ is $q(r) - B(r, p)^{2} / q(p)$. The residual of $p$ against $U + K x$ is $p - (B(r, p) / q(r)) r$ in the same way. Hence both sides equal $(q(r) - B(r, p)^{2} / q(p)) / q(x)$.

**Theorem 1.10 (Product of the innovations).**

$$\forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{anisotropic}, \quad \forall o \in V, \quad o \neq 0 \implies \forall L \in \operatorname{List}(V), \quad \prod_{t \in t_{K o}(L)} t = D_{o}(L) \land (\operatorname{I}(o, L) \iff (\forall t \in t_{K o}(L), \quad t \neq 0)) \land (\operatorname{I}(o, L) \iff D_{o}(L) \neq 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.prod_innovations` (`✓ std3`). ∎

*Citation.* F. R. Gantmacher (1959). *The Theory of Matrices, Volume I*. URL: <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/gantmacher1.pdf#page=131>.

*Commentary.*

Subtracting from each vector a combination of the earlier ones turns the matrix of products into a diagonal matrix without changing its determinant. The diagonal entries are $q(o)$ and the numbers $q(r_{i})$, where $r_{i}$ is the residual of $x_{i}$ against the span of the earlier vectors. Dividing by $q(o)$ and all $q(x_{i})$ gives the product of the innovations if all $x_{i}$ are nonzero. If some $x_{i}$ is zero, both sides vanish.

The left side seems to depend on the order of the list, but the right side does not. So the product of the innovations is the same in every order. This is the simplest function of the innovations with this property.

**Theorem 1.11 (Positive forms over an ordered field).**

$$K \operatorname{ordered} \implies \forall B : V \times V \to K \operatorname{bilinear}, \operatorname{symmetric}, \operatorname{positive}, \quad \forall o \in V, \quad o \neq 0 \implies \forall L \in \operatorname{List}(V), \quad (\forall t \in t_{K o}(L), \quad 0 \leq t \leq 1) \land (0 < D_{o}(L) \iff \operatorname{I}(o, L))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovations_mem_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive means that $q(x) > 0$ for every $x \neq 0$. If $x = u + r$ with $u \in U$ and $r$ orthogonal to $U$, then $q(r)$ lies between $0$ and $q(u) + q(r) = q(x)$. The product of the innovations is positive exactly if none of them vanishes.

## References

- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.Admissible`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.IsResidual`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.gramRatio`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation_exchange`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovation_values`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovations`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.innovations_mem_Icc`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.isResidual_iff_eq_residual`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.prod_innovations`
- Truth anchor: `D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationProduct.residual`
