# Sign agreements and associators of basis vectors

## Abstract

The nullity integer counts sign agreements of two basis vectors and failures of associativity one level lower.

Let $F$ be a field and let $g_{t}$, for natural numbers $t$, be elements of $F$. The algebra $A_{0}$ is $F$ with the identity as conjugation. The algebra $A_{n+1}$ consists of the pairs of elements of $A_{n}$. Its product is $(a, b)(c, d) = (a c + g_{n} d^{*} b, d a + b c^{*})$ and its conjugation is $(a, b)^{*} = (a^{*}, -b)$. The basis vectors of $A_{n+1}$ are $(e_{p}, 0)$ with index $p$ and $(0, e_{p})$ with index $2^{n} + p$, for $p < 2^{n}$. Thus $A_{n}$ has dimension $2^{n}$. In the standard algebras every $g_{t}$ is $-1$. Over the real numbers they are the real numbers, the complex numbers, the quaternions, the octonions, the sedenions and so on.

Indices are natural numbers written in binary. The digit of $a$ at the position of value $2^{t}$ is $\operatorname{bit}_{t}(a)$, and $\operatorname{xor}(a, b)$ is the number whose digits are the sums modulo two of the digits of $a$ and $b$.

Two indices are independent, written $\operatorname{I}(a, b)$, when they are distinct and both nonzero. The integer $\nu_{n}(a, b)$ is defined by halving. At level zero it is zero. At level $n + 1$ put $h = 2^{n}$ and reduce both indices modulo $h$. If the indices lie in the same half of the interval from $0$ to $2 h - 1$, the value is twice the value of the residues at level $n$. If they lie in opposite halves and the residues are independent, it is $h - 4$ minus twice that value. It is zero in the remaining case.

In the standard algebra $e_{a} e_{k} = \sigma_{n}(a, k) e_{\operatorname{xor}(a, k)}$ with a sign $\sigma_{n}(a, k)$. Put $k' = \operatorname{xor}(k, \operatorname{xor}(a, b))$. The products $e_{a} e_{k}$ and $e_{b} e_{k'}$ are multiples of the same basis vector, and so are $e_{a} e_{k'}$ and $e_{b} e_{k}$. The operators of left multiplication by $e_{a}$ and by $e_{b}$ therefore map the plane of $e_{k}, e_{k'}$ to one common plane, and only four signs matter.

**Definition 1.1 (Sign agreement).**

$$\forall n, a, b, k \in \mathbb{N}, \quad \operatorname{agree}_{n}(a, b, k) \iff \sigma_{n}(a, k) \sigma_{n}(a, \operatorname{xor}(k, \operatorname{xor}(a, b))) = \sigma_{n}(b, k) \sigma_{n}(b, \operatorname{xor}(k, \operatorname{xor}(a, b)))$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.Agree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This compares the two maps on the plane of $e_{k}, e_{k'}$ through the products of their two signs.

**Definition 1.2 (The partner of an index).**

$$\forall n \in \mathbb{N}, \quad \forall a, b, k < 2^{n}, \quad \operatorname{partner}(a, b, k) = \operatorname{xor}(k, \operatorname{xor}(a, b))$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.partner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the index $k'$ above. It is again below $2^{n}$.

**Theorem 1.3 (Partners form pairs).**

$$\forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad a \neq b \implies (\forall k < 2^{n}, \quad \operatorname{partner}(a, b, \operatorname{partner}(a, b, k)) = k) \land (\forall k < 2^{n}, \quad \operatorname{partner}(a, b, k) \neq k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.partner_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For $a \neq b$ the $2^{n}$ indices therefore split into $2^{n-1}$ pairs, one for each plane. For $a = b$ every index is its own partner.

**Theorem 1.4 (The two values of a sign).**

$$\forall n, a, b \in \mathbb{N}, \quad \sigma_{n}(a, b) = 1 \lor \sigma_{n}(a, b) = -1$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.sign_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recursive definition of $\sigma_{n}$ multiplies signs of the lower level by $1$ or $-1$ and starts at $1$. No bound on the indices is needed.

**Theorem 1.5 (Counting sign agreements).**

$$\forall n \in \mathbb{N}, \quad \forall a, b < 2^{n}, \quad a \neq b \implies \lvert \{ k < 2^{n} \mid \operatorname{agree}_{n}(a, b, k) \} \rvert = 2 \nu_{n}(a, b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition does not change when $k$ is replaced by its partner, so the set consists of $\nu_{n}(a, b)$ planes. For $a, b$ in the same half, both halves of the values of $k$ contribute the count of level $n - 1$. For $a = i$ and $b = 2^{m} + j$ in opposite halves of level $n = m + 1$ with $i$ and $j$ independent, the comparison at $k$ in one half is the negation of the comparison at the corresponding index in the lower algebra, except at the four values $0$, $i$, $j$ and $\operatorname{xor}(i, j)$. This produces $2^{m} - 4$ minus twice the lower value. If $i$ and $j$ are dependent, no value of $k$ gives an agreement.

The two indices must be distinct. For $a = b$ all $2^{n}$ values of $k$ give an agreement, while $\nu_{n}(a, a) = 0$.

**Theorem 1.6 (Counting failures of associativity).**

$$\forall F \operatorname{field}, 2 \neq 0 \operatorname{in} F, \quad \forall m \in \mathbb{N}, \quad \forall i, j < 2^{m}, \quad \nu_{m+1}(i, 2^{m} + j) = \lvert \{ k < 2^{m} \mid (e_{i} e_{k}) e_{j} \neq e_{i} (e_{k} e_{j}) \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.nu_eq_ncard_associator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The products on the right are formed in the standard algebra $A_{m}$ over $F$. The statement holds for all $i, j$, including equal indices and the index zero, where both sides vanish. In the octonions, $m = 3$, two distinct imaginary units $e_{i}, e_{j}$ associate with the units of the quaternion algebra they generate and with no other unit. This gives $4$ on both sides.

Both triple products are the same basis vector up to sign. For independent $i, j$ the two signs differ exactly when the comparison in the preceding theorem fails for $i$ and $j$ at level $m$ and $k$ is not one of $0$, $i$, $j$, $\operatorname{xor}(i, j)$. For dependent indices the algebra generated by $e_{i}, e_{j}$ and $e_{k}$ is associative.

In characteristic two all signs are $1$ and the algebra is associative, so the count is always $0$. The left side does not depend on the field and equals $\nu_{4}(1, 10) = 4$ for $m = 3$, $i = 1$ and $j = 2$.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.Agree`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.nu_eq_ncard_associator`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.partner`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.partner_involution`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.sign_cases`
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/DoublingAlgebra](DoublingAlgebra.md)
- Dependency: [D5/S3/Algebra/CayleyDicksonNullity/PairNullity](PairNullity.md)
