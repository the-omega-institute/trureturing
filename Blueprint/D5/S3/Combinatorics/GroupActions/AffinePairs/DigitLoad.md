# The Load of a Pair of Words over the Field with Four Elements

## Abstract

The load of a pair of words over the field with four elements adds a parity for every digit of the first word and the number of ones in the second word. Its distribution over the pairs with a given difference depends only on the number of odd digits of the difference.

The field with four elements is $\mathbb{F}_{4} = \{ 0, 1, \omega, \omega + 1 \}$ with $\omega^{2} = \omega + 1$. Every element has the form $a + b\omega$ with $a, b \in \{ 0, 1 \}$, so it is a pair of bits. The coordinates are $\operatorname{re}(a + b\omega) = a$ and $\operatorname{im}(a + b\omega) = b$. They are added modulo two, and a value modulo two is read as the number $0$ or $1$ when it occurs in a sum of numbers.

The words of length $n$ over a set $K$ are written as functions $x : \iota \to K$, where $\iota$ is a set of $n$ coordinates. In this section $K = \mathbb{F}_{4}$, and the entries $x_{i}$ are called digits.

The load of a pair $(x, y)$ counts the digits of $x$ whose two bits are different and all bits of $y$ that are $1$. Affine maps change this number. By `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.invariant_iff_difference` a function that does not change under them depends only on the difference $x - y$. How far can the load of two pairs with the same difference differ, and which values occur?

**Definition 1.1 (The list of the four digits).**

$$\begin{aligned}&\operatorname{elements}(\mathbb{F}_{4}) = \{ 0, 1, \omega, \omega + 1 \}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.scalarFintype` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This list is used for sums over all digits and over all words.

**Definition 1.2 (The load of two digits).**

$$\begin{aligned}&\forall(u, v \in \mathbb{F}_{4}), \;\operatorname{digitLoad}(u, v) = (\operatorname{re}(u) + \operatorname{im}(u)) + \operatorname{re}(v) + \operatorname{im}(v)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.digitLoad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum in parentheses is taken modulo two. The value lies between $0$ and $3$.

**Definition 1.3 (Odd digits).**

$$\begin{aligned}&\forall(u \in \mathbb{F}_{4}), \;\operatorname{oddDigit}(u) = (\operatorname{re}(u) + \operatorname{im}(u))\;\operatorname{mod}\;2\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddDigit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is $1$ for $u = 1$ and $u = \omega$. It is $0$ for $u = 0$ and $u = \omega + 1$. The digits with value $1$ are called odd.

**Definition 1.4 (The load of a pair of words).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](x, y \in \mathbb{F}_{4}^{\iota}), \;\operatorname{load}(x, y) = \sum_{i \in \iota}\operatorname{digitLoad}(x_{i}, y_{i})\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For words of length $n$ the load lies between $0$ and $3n$.

**Definition 1.5 (The number of odd digits).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](d \in \mathbb{F}_{4}^{\iota}), \;\operatorname{odd}(d) = \sum_{i \in \iota}\operatorname{oddDigit}(d_{i})\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiplication of a word by a nonzero digit usually changes this number. For example, the word with all digits equal to $1$ has $n$ odd digits, and the word with all digits equal to $\omega + 1$ has none.

**Definition 1.6 (The generating polynomial).**

$$\begin{aligned}&\forall(n, s \in \mathbb{N}), \;P_{n, s} = t^{s}(3 + t^{2})^{s}(1 + 3t^{2})^{n - s} \in \mathbb{N}[t]\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.loadPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The polynomial is used for $s \leq n$. Its exponents have the form $s + 2j$ with $0 \leq j \leq n$, and the coefficients add up to $4^{n}$.

**Theorem 1.7 (Pairs with a given difference).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](d \in \mathbb{F}_{4}^{\iota}), \;\operatorname{with}\;n = \lvert \iota \rvert , \;s = \operatorname{odd}(d),\\&\quad \sum_{x \in \mathbb{F}_{4}^{\iota}}t^{\operatorname{load}(x, x - d)} = P_{n, s}\\&\quad \land \;\{ \operatorname{load}(x, x - d) \mid x \in \mathbb{F}_{4}^{\iota} \} = \{ s + 2j \mid j \in \mathbb{N}, \;j \leq n \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.difference_class_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient of $t^{k}$ on the left is the number of pairs with difference $d$ and load $k$. The load of a pair has the same parity as the number of odd digits of the difference.

The digits are independent, so the sum is a product with one factor for each digit. Let $e$ be a digit of the difference and let $u$ run through the four digits. If $e$ is not odd, the values of $\operatorname{digitLoad}(u, u - e)$ are $0, 2, 2, 2$. If $e$ is odd, they are $1, 1, 1, 3$. The factors are $1 + 3t^{2}$ and $t(3 + t^{2})$.

**Theorem 1.8 (The load on an orbit of an affine group).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](H : \operatorname{Type})\;[\operatorname{Group}(H)]\;[\operatorname{DistribMulAction}(H, \mathbb{F}_{4}^{\iota})](x, y \in \mathbb{F}_{4}^{\iota}),\\&\quad \operatorname{with}\;n = \lvert \iota \rvert , \;O = \operatorname{orbit}(\operatorname{Aff}(H, \mathbb{F}_{4}^{\iota}), (x, y)), \;D = \operatorname{orbit}(H, x - y),\\&\quad \sum_{p \in O}t^{\operatorname{load}(p)} = \sum_{d \in D}P_{n, \operatorname{odd}(d)}\\&\quad \land \;\{ \operatorname{load}(p) \mid p \in O \} = \{ \operatorname{odd}(d) + 2j \mid d \in D, \;j \in \mathbb{N}, \;j \leq n \}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.affine_orbit_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $H$ is any group of automorphisms of the additive group of words, and $\operatorname{Aff}(H, V)$ is the group of the maps $w \mapsto hw + t$. By `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff` the orbit $O$ is the union of the sets of pairs with difference $d \in D$. The previous theorem describes each of them.

**Theorem 1.9 (The mean load).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](S \subseteq \mathbb{F}_{4}^{\iota} \times \mathbb{F}_{4}^{\iota})\;[\operatorname{Finite}(S)],\\&\quad (\forall u \in \mathbb{F}_{4}, \;\forall(x, y) \in S, \;(x + \mathbf{u}, y + \mathbf{u}) \in S) \Rightarrow 2\sum_{p \in S}\operatorname{load}(p) = 3 \cdot \lvert \iota \rvert \cdot \lvert S \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.two_mul_sum_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word $\mathbf{u}$ has all its digits equal to $u$. The mean load on $S$ is $3n/2$. This applies to every orbit of an affine group, however much its values are spread. It needs only the four translations by constant words, applied to both entries at once.

If $u$ runs through the four digits, so do $x_{i} + u$ and $y_{i} + u$. The sum of the four digit loads is always $2 + 4 = 6$.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.invariant_iff_difference`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits.mem_orbit_pair_iff`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.affine_orbit_load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.difference_class_load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.digitLoad`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.loadPolynomial`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddDigit`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.scalarFintype`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.two_mul_sum_load`
- Dependency: [D5/S3/Combinatorics/GroupActions/AffinePairs/DifferenceOrbits](DifferenceOrbits.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AffineGroupOrder](../../../Quantum/Algebra/AffineWalsh/AffineGroupOrder.md)
