# Cayley–Dickson algebras with arbitrary parameters

## Abstract

Products and conjugates of the basis vectors in iterated Cayley–Dickson doublings over a field with arbitrary parameters.

The Cayley–Dickson process doubles an algebra with a conjugation. Started at the real numbers with all parameters equal to $-1$ it produces the complex numbers, the quaternions, the octonions and the sedenions, in dimensions $2$, $4$, $8$ and $16$. The quaternions are not commutative, and the octonions are not associative. Here the process starts at an arbitrary field $F$, and every doubling has its own parameter.

Indices are natural numbers written in binary. The digit of $a$ at the position of value $2^{t}$ is $\operatorname{bit}_{t}(a)$, and $\operatorname{xor}(a, b)$ is the number whose digits are the sums modulo two of the digits of $a$ and $b$.

**Definition 1.1 (The underlying space).**

$$\forall g : \mathbb{N} \to F, \quad \forall n \in \mathbb{N}, \quad A(g, 0) = F \land A(g, n + 1) = A(g, n) \times A(g, n)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.CD` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parameters $g$ are part of the notation because the product depends on them.

**Definition 1.2 (Conjugation).**

$$(\forall c \in A(g, 0), \quad c^{*} = c) \land (\forall n \in \mathbb{N}, \quad \forall a, b \in A(g, n), \quad (a, b)^{*} = (a^{*}, -b))$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.conj` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Conjugation is a linear map that equals its own inverse.

**Definition 1.3 (The product).**

$$\forall n \in \mathbb{N}, \quad \forall a, b, c, d \in A(g, n), \quad (a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.cdMul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On $A(g, 0) = F$ the product is that of the field. The product is bilinear, has the unit $e_{0}$ and satisfies $(x y)^{*} = y^{*} x^{*}$.

**Definition 1.4 (Elements of a doubling).**

$$\forall n \in \mathbb{N}, \quad \forall a, b \in A(g, n), \quad \operatorname{pair}(a, b) = (a, b) \in A(g, n + 1)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.pair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the pair notation, with its type fixed to the doubled algebra.

**Theorem 1.5 (Product and conjugate of pairs).**

$$\forall n \in \mathbb{N}, \quad \forall a, b \in A(g, n), \quad (\forall c, d \in A(g, n), \quad \operatorname{pair}(a, b) \operatorname{pair}(c, d) = \operatorname{pair}(a c + g_{n} d^{*} b, d a + b c^{*})) \land \operatorname{pair}(a, b)^{*} = \operatorname{pair}(a^{*}, -b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.pair_operations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

These are the defining formulas of the doubling, stated for the multiplication and the conjugation of the algebra $A(g, n + 1)$.

**Theorem 1.6 (Indices and halves).**

$$\forall n \in \mathbb{N}, \quad (\forall a < 2^{n+1}, \quad a < 2^{n} \lor \exists i < 2^{n}, \quad a = 2^{n} + i) \land \forall i, j < 2^{n}, \quad \operatorname{xor}(i, 2^{n} + j) = 2^{n} + \operatorname{xor}(i, j) \land \operatorname{xor}(2^{n} + i, j) = 2^{n} + \operatorname{xor}(i, j) \land \operatorname{xor}(2^{n} + i, 2^{n} + j) = \operatorname{xor}(i, j)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.index_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An index below $2^{n+1}$ belongs to the first or to the second copy of the smaller algebra. The other three equations say how the top digit behaves when digits are added modulo two.

**Definition 1.7 (The basis vectors).**

$$(\forall p \in \mathbb{N}, \quad e_{p} = 1 \in A(g, 0)) \land \forall n, p \in \mathbb{N}, \quad e_{p} = \begin{cases} (e_{p}, 0) & p < 2^{n} \\ (0, e_{p - 2^{n}}) & 2^{n} \leq p \end{cases} \in A(g, n + 1)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.e` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At level zero only the index zero is used. In the second formula the vectors on the right belong to $A(g, n)$. The binary digits of an index $p < 2^{n}$ record in which copy the vector lies at each doubling.

**Definition 1.8 (Norm of a basis vector).**

$$\forall n, a \in \mathbb{N}, \quad N_{n}(a) = \prod_{t < n, \operatorname{bit}_{t}(a) = 1} (- g_{t})$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.nrm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the standard algebras every norm is $1$.

**Definition 1.9 (Structure constants).**

$$\forall n, a, b \in \mathbb{N}, \quad c_{n}(a, b) = \sigma_{n}(a, b) \prod_{t < n, \operatorname{bit}_{t}(a) = \operatorname{bit}_{t}(b) = 1} (- g_{t})$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.coeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sign $\sigma_{n}(a, b)$ is the recursive integer sign of the standard algebra. It is $1$ for $n = 0$. For $n + 1$ and $p, q < 2^{n}$ it satisfies $\sigma_{n+1}(p, q) = \sigma_{n}(p, q)$, $\sigma_{n+1}(p, 2^{n} + q) = \sigma_{n}(q, p)$, $\sigma_{n+1}(2^{n} + p, q) = \varepsilon(q) \sigma_{n}(p, q)$ and $\sigma_{n+1}(2^{n} + p, 2^{n} + q) = - \varepsilon(q) \sigma_{n}(q, p)$, where $\varepsilon(0) = 1$ and $\varepsilon(q) = -1$ for $q \neq 0$.

**Definition 1.10 (The standard parameters).**

$$\forall t \in \mathbb{N}, \quad \operatorname{std}_{t} = -1$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.std` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The algebra with these parameters is called the standard algebra.

**Definition 1.11 (The ordered basis).**

$$\forall n \in \mathbb{N}, \quad \operatorname{basis}(g, n) = (e_{k})_{0 \leq k < 2^{n}}$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.basis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vectors with indices below $2^{n}$ form a basis of $A(g, n)$. Its order is that of the indices.

**Theorem 1.12 (Products of basis vectors).**

$$\forall g : \mathbb{N} \to F, \quad \forall n \in \mathbb{N}, \quad (\forall k < 2^{n}, \quad \operatorname{basis}(g, n)_{k} = e_{k}) \land (\forall a, b < 2^{n}, \quad e_{a} e_{b} = c_{n}(a, b) e_{\operatorname{xor}(a, b)}) \land (\forall a, r < 2^{n}, \quad \forall x \in A(g, n), \quad [e_{a} x]_{r} = c_{n}(a, \operatorname{xor}(a, r)) [x]_{\operatorname{xor}(a, r)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.basis_products` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $[x]_{r}$ is the coordinate of $x$ at $e_{r}$. The product of two basis vectors is a multiple of one basis vector, and the third clause says that left multiplication by a basis vector permutes the coordinates and rescales them.

The proof is an induction on $n$ with four cases, according to the halves in which $a$ and $b$ lie. In each case the product formula leaves one product in $A(g, n)$. If both indices lie in the upper half, the new factor is $g_{n}$ and the sign acquires a minus, which gives the factor $- g_{n}$.

**Theorem 1.13 (Conjugates and norms).**

$$\forall g : \mathbb{N} \to F, \quad \forall n \in \mathbb{N}, \quad \forall a < 2^{n}, \quad e_{a}^{*} = \begin{cases} e_{a} & a = 0 \\ - e_{a} & a \neq 0 \end{cases} \quad \land \quad e_{a} e_{a}^{*} = N_{n}(a) \cdot 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.star_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation fixes $e_{0} = 1$ and changes the sign of every other basis vector. The second clause identifies the number $N_{n}(a)$ as the norm of $e_{a}$. Both follow by induction on $n$ from the product and conjugation formulas.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.CD`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.basis`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.basis_products`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.cdMul`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.coeff`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.conj`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.e`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.index_halves`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.nrm`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.pair`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.pair_operations`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.star_basis`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra.std`
- Dependency: [D5/S3/Algebra/CayleyDicksonCrossHalfRank](../CayleyDicksonCrossHalfRank.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonLeftRank](../CayleyDicksonLeftRank.md)
