# Loads on the Orbits of Three Affine Groups

## Abstract

On an orbit of the affine group with scalar linear part, the distribution of the load depends only on how often each nonzero digit occurs in the difference. If every coordinate has its own scalar, the loads on the orbit of two different words fill an interval.

The field with four elements is $\mathbb{F}_{4} = \{ 0, 1, \omega, \omega + 1 \}$ with $\omega^{2} = \omega + 1$. The words of length $n$ over a set $K$ are written as functions $x : \iota \to K$, where $\iota$ is a set of $n$ coordinates. The load of a pair of words is $\operatorname{load}(x, y) = \sum_{i}\operatorname{digitLoad}(x_{i}, y_{i})$, and $\operatorname{odd}(d)$ is the number of digits $1$ and $\omega$ in the word $d$. They are defined in `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load` and `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddCount`.

The group $\operatorname{Aff}(H, V)$ consists of the maps $w \mapsto hw + t$ with $h \in H$ and $t \in V$. The group of nonzero digits is $\mathbb{F}_{4}^{*} = \{ 1, \omega, \omega + 1 \}$. The polynomials $P_{n, s} = t^{s}(3 + t^{2})^{s}(1 + 3t^{2})^{n - s}$ count the pairs with a given difference by their load, by `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.difference_class_load`. The linear part $H$ will be $\mathbb{F}_{4}^{*}$, which acts by scalar multiplication, the group $(\mathbb{F}_{4}^{*})^{\iota}$, which has a scalar for every coordinate, or the group $\operatorname{Mon}(\mathbb{F}_{4}, \iota)$ of scalings and permutations of the coordinates from `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomialGroup`.

**Definition 1.1 (The number of digits with a given value).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](d \in \mathbb{F}_{4}^{\iota})(e \in \mathbb{F}_{4}), \;\operatorname{count}(d, e) = \lvert \{ i \in \iota \mid d_{i} = e \} \rvert\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.digitCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The number of odd digits of $d$ is $\operatorname{count}(d, 1) + \operatorname{count}(d, \omega)$.

**Theorem 1.2 (One scalar for all coordinates).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](x, y \in \mathbb{F}_{4}^{\iota})(a, b, c \in \mathbb{N}),\\&\quad \operatorname{count}(x - y, 1) = a \Rightarrow \operatorname{count}(x - y, \omega) = b \Rightarrow \operatorname{count}(x - y, \omega + 1) = c \Rightarrow\\&\quad \operatorname{with}\;n = \lvert \iota \rvert , \;O = \operatorname{orbit}(\operatorname{Aff}(\mathbb{F}_{4}^{*}, \mathbb{F}_{4}^{\iota}), (x, y)), \;R = \{ \operatorname{load}(p) \mid p \in O \},\\&\quad \quad (x = y \Rightarrow \sum_{p \in O}t^{\operatorname{load}(p)} = P_{n, 0})\\&\quad \quad \land \;(x \neq y \Rightarrow \sum_{p \in O}t^{\operatorname{load}(p)} = P_{n, a + b} + P_{n, a + c} + P_{n, b + c})\\&\quad \quad \land \;R = \{ s + 2j \mid s \in \{ a + b, a + c, b + c \}, \;j \in \mathbb{N}, \;j \leq n \}\\&\quad \quad \land \;\operatorname{min}\;R = a + b + c - \operatorname{max}(a, b, c)\\&\quad \quad \land \;\operatorname{max}\;R = 2n + (a + b + c) - \operatorname{min}(a, b, c)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication by $\omega$ sends $1$ to $\omega$, $\omega$ to $\omega + 1$ and $\omega + 1$ to $1$. So the three multiples of the difference have $a + b$, $a + c$ and $b + c$ odd digits. The rest is `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.affine_orbit_load`.

The sum $a + b + c$ is the Hamming distance of $x$ and $y$. Two orbits with the same distance can have different ranges of the load. For $n = 3$ the differences $(1, 1, 1)$ and $(1, \omega, \omega + 1)$ give the ranges $\{ 0, 2, 3, 4, 5, 6, 7, 9 \}$ and $\{ 2, 4, 6, 8 \}$.

**Theorem 1.3 (Orbits that contain both extreme loads).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](x, y \in \mathbb{F}_{4}^{\iota}), \;\operatorname{with}\;n = \lvert \iota \rvert , \;R = \{ \operatorname{load}(p) \mid p \in \operatorname{orbit}(\operatorname{Aff}(\mathbb{F}_{4}^{*}, \mathbb{F}_{4}^{\iota}), (x, y)) \},\\&\quad (0 \in R \land 3n \in R \Leftrightarrow \exists u \in \mathbb{F}_{4}^{*}, \;\forall i \in \iota, \;x_{i} - y_{i} = u)\\&\quad \land \;((\exists u \in \mathbb{F}_{4}^{*}, \;\forall i \in \iota, \;x_{i} - y_{i} = u) \Rightarrow R = \{ 2j \mid j \leq n \} \cup \{ n + 2j \mid j \leq n \})\\&\quad \land \;(2 \leq n \Rightarrow \neg(\{ v \in \mathbb{N} \mid v \leq 3n \} \subseteq R))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_full_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pairs whose difference is a nonzero constant word form a single orbit. It is the only one with the full spread from $0$ to $3n$, but for $n \geq 2$ even this orbit misses a value. For $n = 3$ it misses $1$ and $8$.

**Theorem 1.4 (One scalar for every coordinate).**

$$\begin{aligned}&\forall(\iota : \operatorname{Type})\;[\operatorname{Fintype}(\iota)](x, y \in \mathbb{F}_{4}^{\iota}), \;\operatorname{with}\;n = \lvert \iota \rvert , \;R(H) = \{ \operatorname{load}(p) \mid p \in \operatorname{orbit}(\operatorname{Aff}(H, \mathbb{F}_{4}^{\iota}), (x, y)) \},\\&\quad (x = y \Rightarrow R((\mathbb{F}_{4}^{*})^{\iota}) = \{ 2j \mid j \leq n \})\\&\quad \land \;(x \neq y \Rightarrow R((\mathbb{F}_{4}^{*})^{\iota}) = \{ v \in \mathbb{N} \mid v \leq 2n + \operatorname{dist}(x, y) \})\\&\quad \land \;R(\operatorname{Mon}(\mathbb{F}_{4}, \iota)) = R((\mathbb{F}_{4}^{*})^{\iota})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.coordinate_orbit_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $\operatorname{dist}(x, y)$ is the number of coordinates where $x$ and $y$ differ. The third line says that permutations of the coordinates add no new values.

Every nonzero digit of the difference can be made odd or not odd by its own scalar. So the number $s$ of odd digits takes all values from $0$ to $\operatorname{dist}(x, y)$, and the loads are the numbers $s + 2j$ with $j \leq n$. All values from $0$ to $3n$ occur exactly if $x$ and $y$ differ in every coordinate.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups.monomialGroup`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.affine_orbit_load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.difference_class_load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad.oddCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.coordinate_orbit_load`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.digitCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_full_range`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/AffinePairs/OrbitLoads.scalar_orbit_load`
- Dependency: [D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups](CoordinateGroups.md)
- Dependency: [D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad](DigitLoad.md)
