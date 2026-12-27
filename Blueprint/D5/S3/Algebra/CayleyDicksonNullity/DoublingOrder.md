# Two doubling conventions

## Abstract

The two usual orders of factors in the Cayley–Dickson doubling give isomorphic algebras with matching basis vectors.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Many texts use the other order of factors, $(a, b)(c, d) = (a c + g_{n} d b^{*}, a^{*} d + c b)$. Multiplication tables in the two conventions differ by signs. The theorem below gives an explicit reason why results about ranks, zero divisors and norms do not depend on the choice.

**Definition 1.1 (The other product).**

$$\forall n \in \mathbb{N}, \quad \forall a, b, c, d \in A_{n}, \quad (a, b) \cdot (c, d) = (a \cdot c + g_{n} (d \cdot b^{*}), a^{*} \cdot d + c \cdot b)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.altMul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On $A_{0} = F$ it is the product of the field. The conjugation is the same as before.

**Theorem 1.2 (The two products are isomorphic).**

$$\forall g : \mathbb{N} \to F, \quad \forall n \in \mathbb{N}, \quad \exists \phi : A_{n} \to A_{n} \operatorname{linear} \operatorname{and} \operatorname{bijective}, \quad (\forall x, y \in A_{n}, \quad \phi(x y) = \phi(x) \cdot \phi(y)) \land (\forall x \in A_{n}, \quad \phi(x^{*}) = \phi(x)^{*}) \land \phi(1) = 1 \land (\forall a < 2^{n}, \quad \phi(e_{a}) = e_{a} \lor \phi(e_{a}) = - e_{a})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.exists_doubling_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The point stands for the other product. No condition is imposed on the field or on the parameters, which may vanish.

Given such a map $\phi$ on $A_{n}$, the map on $A_{n+1}$ is $(a, b) \mapsto (\phi(a), \phi(b)^{*})$. Because $\phi$ respects products and conjugation, the second component $d a + b c^{*}$ becomes $\phi(a)^{*} \cdot \phi(d)^{*} + \phi(c) \cdot \phi(b)^{*}$, which is the second component of the other product. The first component is checked in the same way.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.altMul`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.exists_doubling_equiv`
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra](DoublingAlgebra.md)
