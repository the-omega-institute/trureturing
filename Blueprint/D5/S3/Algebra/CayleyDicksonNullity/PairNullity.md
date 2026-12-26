# The nullity integer of two binary indices

## Abstract

An integer attached to two binary indices, with its closed form, support, distribution and total.

For two indices $a, b < 2^{n}$ the integer $\nu_{n}(a, b)$ defined here is the dimension of the space annihilated by the element $e_{a} + e_{b}$ of the standard Cayley–Dickson algebra with $2^{n}$ basis vectors. That fact is proved for all characteristics other than two in a separate document. The present results concern the integer itself and use only elementary counting.

Indices are natural numbers written in binary. The digit of $a$ at the position of value $2^{t}$ is $\operatorname{bit}_{t}(a)$, and $\operatorname{xor}(a, b)$ is the number whose digits are the sums modulo two of the digits of $a$ and $b$.

**Definition 1.1 (Independent indices).**

$$\forall a, b \in \mathbb{N}, \quad \operatorname{I}(a, b) \iff (a \neq 0 \land b \neq 0 \land a \neq b)$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.Indep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two digit vectors over the field with two elements are linearly independent exactly when both are nonzero and they differ.

**Definition 1.2 (The nullity integer).**

$$\forall n, a, b \in \mathbb{N}, \quad \nu_{0}(a, b) = 0 \land \nu_{n+1}(a, b) = \begin{cases} 2 \nu_{n}(i, j) & (a < 2^{n} \iff b < 2^{n}) \\ 2^{n} - 4 - 2 \nu_{n}(i, j) & \neg (a < 2^{n} \iff b < 2^{n}) \land \operatorname{I}(i, j) \\ 0 & \operatorname{else} \end{cases} \quad (i = a \operatorname{mod} 2^{n}, j = b \operatorname{mod} 2^{n})$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indices $a, b$ range over all natural numbers. For $a, b < 2^{n+1}$ the first line is the case of two indices in the same half. Subtraction is subtraction of natural numbers, which gives zero whenever the difference would be negative. The next theorem shows that this never happens.

**Definition 1.3 (Parity of a range of digits).**

$$\forall k, l, u \in \mathbb{N}, \quad \operatorname{X}(k, l, u) = ( \sum_{l \leq t < u} \operatorname{bit}_{t}(k) ) \operatorname{mod} 2$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.digitXor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the parity of the number of digits equal to one in the positions from $l$ to $u - 1$.

**Definition 1.4 (Length of the initial run).**

$$\forall w, x \in \mathbb{N}, \quad \rho_{w}(x) = \max \{ r \leq w \mid \forall t, \quad w - r \leq t < w \implies \operatorname{bit}_{t}(x) = \operatorname{bit}_{w-1}(x) \}$$

*Formalization.* `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.initialRun` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write $x$ with exactly $w$ binary digits, with leading zeros if necessary. The number $\rho_{w}(x)$ is the length of the longest initial segment that consists of equal digits. For $w = 0$ it is zero.

**Theorem 1.5 (The recursion holds in the integers).**

$$\forall n, a, b \in \mathbb{N}, \quad ((a < 2^{n} \iff b < 2^{n}) \implies \nu_{n+1}(a, b) = 2 \nu_{n}(i, j)) \land (\neg (a < 2^{n} \iff b < 2^{n}) \land \operatorname{I}(i, j) \implies \nu_{n+1}(a, b) = 2^{n} - 4 - 2 \nu_{n}(i, j) \operatorname{in} \mathbb{Z}) \land (\neg (a < 2^{n} \iff b < 2^{n}) \land \neg \operatorname{I}(i, j) \implies \nu_{n+1}(a, b) = 0) \quad (i = a \operatorname{mod} 2^{n}, j = b \operatorname{mod} 2^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_recursion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the second clause the difference is formed in the integers. The content is the bound $2 \nu_{n}(i, j) \leq 2^{n} - 4$ for independent $i, j < 2^{n}$. It follows by induction from the two cases of the definition.

**Theorem 1.6 (Symmetry).**

$$\forall n, a, b \in \mathbb{N}, \quad \nu_{n}(a, b) = \nu_{n}(b, a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The definition treats the two indices alike, and independence is a symmetric relation. The statement follows by induction on $n$.

**Theorem 1.7 (Indices in opposite halves).**

$$\forall n \in \mathbb{N}, \quad \forall i, j < 2^{n}, \quad (\operatorname{I}(i, j) \implies \nu_{n+1}(i, 2^{n} + j) + 4 + 2 \nu_{n}(i, j) = 2^{n}) \land (\neg \operatorname{I}(i, j) \implies \nu_{n+1}(i, 2^{n} + j) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first index lies in the lower half and the second one in the upper half, so $i$ and $j$ are the residues modulo $2^{n}$. The equation is written without subtraction. For $n = 3$ and $i = 1$, $j = 2$ it reads $4 + 4 + 0 = 8$.

**Theorem 1.8 (The number of independent pairs).**

$$\forall n \in \mathbb{N}, \quad \lvert \{ (a, b) \mid a, b < 2^{n}, \operatorname{I}(a, b) \} \rvert = (2^{n} - 1)(2^{n} - 2) \land \lvert \{ (a, b) \mid a, b < 2^{n}, \neg \operatorname{I}(a, b) \} \rvert = 3 \cdot 2^{n} - 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.card_indep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independent pairs are the ordered pairs of distinct elements among the $2^{n} - 1$ nonzero indices. The other pairs have a zero entry or two equal entries. For $n = 3$ the two numbers are $42$ and $22$.

**Theorem 1.9 (Closed form).**

$$\forall n, a, b \in \mathbb{N}, \quad (\neg \operatorname{I}(a, b) \implies \nu_{n}(a, b) = 0) \land (a < 2^{n} \land b < 2^{n} \land \operatorname{I}(a, b) \implies \exists r \leq n, \quad r = \min \{ k \mid \operatorname{I}(a \operatorname{mod} 2^{k}, b \operatorname{mod} 2^{k}) \} \land \nu_{n}(a, b) = 4 \sum_{3 \leq s < n} 2^{n-1-s} \operatorname{X}(\operatorname{xor}(a, b), \max(s, r), n))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_closed_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause holds for all natural numbers $a, b$. In the second clause the bounds on $a$ and $b$ cannot be dropped. For $n = 4$, $a = 17$ and $b = 2$ the value is $4$, because $17$ is not below $8$ and has the residue $1$ modulo $8$, while the sum is $0$.

The number $r$ is the least number of low digits at which the two indices are already independent. A digit of $\operatorname{xor}(a, b)$ is one exactly where the digits of $a$ and $b$ differ, so it records whether the halving step at that position stays in one half or crosses to the other.

The proof iterates the recursion. A step from level $n$ to level $n + 1$ in one half doubles the sum. A crossing step replaces a value $v$ by $2^{n} - 4 - 2 v$. Here $2^{n} - 4$ is four times the sum of the powers $2^{n-s}$ over $3 \leq s \leq n$. Subtracting twice the formula for $v$ therefore complements every parity in the sum and adds a new last term with parity one, as the additional digit one of $\operatorname{xor}(a, b)$ requires.

**Theorem 1.10 (Support).**

$$\forall n, a, b, t \in \mathbb{N}, \quad a < 2^{n} \land b < 2^{n} \land \operatorname{bit}_{t}(a) \neq \operatorname{bit}_{t}(b) \land (\forall s > t, \quad \operatorname{bit}_{s}(a) = \operatorname{bit}_{s}(b)) \implies (\nu_{n}(a, b) \neq 0 \iff 3 \leq t \land \operatorname{I}(a \operatorname{mod} 2^{t}, b \operatorname{mod} 2^{t}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_ne_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypothesis says that $t$ is the highest position in which the two indices differ. Above it the value is only doubled. At position $t$ the two residues lie in opposite halves, and $2^{t} - 4 - 2 v$ is positive for $t \geq 3$ by the bound on $v$. For $t = 2$ it equals zero.

**Theorem 1.11 (Distribution of the values).**

$$\forall n \geq 3, \quad \{ \nu_{n}(a, b) \mid a, b < 2^{n}, a \neq b \} = \{ 4 x \mid x < 2^{n-3} \} \land (\forall x < 2^{n-3}, \quad \lvert \{ (a, b) \mid a, b < 2^{n}, a \neq b, \nu_{n}(a, b) = 4 x \} \rvert = 3 \cdot 2^{n-1} (2 \rho_{n-3}(x) + 1) + 3 \cdot 2^{n-1-\rho_{n-3}(x)} + \delta(x)) \land \lvert \{ (a, b) \mid a < b < 2^{n}, \nu_{n}(a, b) = 0 \} \rvert = 2^{n-2} (6 n - 5) + 2 \land (4 \leq n \implies \lvert \{ (a, b) \mid a < b < 2^{n}, \nu_{n}(a, b) = 2^{n-1} - 4 \} \rvert = 2^{n-2} (6 n - 15) + 6) \quad (\delta(0) = 5 \cdot 2^{n} - 8, \quad \delta(x) = 0 \operatorname{for} x \neq 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The values are all multiples of four below $2^{n-1}$. The number of ordered pairs with value $4 x$ depends on $x$ only through the length of its initial run of equal digits, apart from the additional term at $x = 0$. The last two clauses count unordered pairs with the smallest and with the largest value.

Neither bound on $n$ can be lowered. For $n = 2$ all $6$ unordered pairs have the value $0$, while the third clause would give $9$. For $n = 3$ the smallest and the largest value are both $0$, and all $28$ unordered pairs have it, while the last clause would give $12$.

For $n = 4$ the values are $0$ and $4$. There are $78$ unordered pairs with value $0$ and $42$ with value $4$, which together are the $120$ pairs of distinct indices below $16$.

The recursion counts the pairs at level $n + 1$ from those at level $n$. Pairs in one half have the value $4 (2 y)$, where $4 y$ is the value of the residues. Independent residues in opposite halves give the value $4 (2 z + 1)$, where the residues have the value $4 (2^{n-3} - 1 - z)$. All other pairs have value zero. Appending a digit to $x$ and complementing it change the length of the initial run in the way the formula describes.

**Theorem 1.12 (Total over all pairs).**

$$\forall n \in \mathbb{N}, \quad \sum_{b < 2^{n+1}} \sum_{a < b} \nu_{n+1}(a, b) = (2^{n} - 1)(2^{n} - 2)(2^{n} - 4)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.sum_nu` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For $n = 0$ and $n = 1$ the factor $2^{n} - 4$ is read as zero, and both sides vanish. For $n = 3$ the total is $168$, which is $42$ times $4$. The recursion gives a linear recursion for the total. The pairs in opposite halves contribute $(2^{n} - 1)(2^{n} - 2)$ times $2^{n} - 4$ minus a multiple of the previous total, and the pairs in one half contribute the same multiple with the opposite sign.

## References

- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.Indep`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.card_indep`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.digitXor`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.initialRun`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_closed_form`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_distribution`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_ne_zero_iff`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_opposite`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_recursion`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_symm`
- Truth anchor: `D5/S3/Algebra/CayleyDicksonNullity/PairNullity.sum_nu`
