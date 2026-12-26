# Transvections, level subgroups and even row operations

## Abstract

Transvections, level subgroups and the reduction of an integral column by even row operations.

All rings are commutative. For a finite set $I$ and a ring $R$, $\operatorname{SL}_{I}(R)$ is the group of matrices of determinant one with rows and columns indexed by $I$ and entries in $R$. For $I = \{ i \in \mathbb{N} \mid 1 \leq i \leq n \}$ it is written $\operatorname{SL}_{n}(R)$. The unit vectors are $e_{i}$, the vector $u$ has all coordinates equal to $1$, and $v \cdot w$ is the sum of the products $v_{i} w_{i}$. The entry $\delta_{i j}$ of the identity matrix is $1$ for $i = j$ and $0$ otherwise.

For $i \neq j$ the transvection $E_{i j}(r) = 1 + r e_{i} e_{j}^{T}$ is the identity matrix with the additional entry $r$ in row $i$ and column $j$. Multiplication by it adds $r$ times coordinate $j$ of a vector to coordinate $i$.

The Euclidean algorithm turns an integral column with coprime entries into a unit vector by adding multiples of one entry to another. If only even multiples may be added, the parity of every entry is fixed. The results below show that nothing else is preserved, and they reduce questions about generators of a group of matrices to questions about moving single columns.

**Definition 1.1 (Rank-one unimodular matrices).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall v, w \in R^{I}, \quad w \cdot v = 0 \implies S(v, w) = 1 + v w^{T} \in \operatorname{SL}_{I}(R)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shear` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The determinant is $1 + w \cdot v = 1$. The transvection $E_{i j}(r)$ is $S(r e_{i}, e_{j})$.

**Definition 1.2 (Matrices supported in a block).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall S \subseteq I, \quad B_{S} = \{ g \in \operatorname{SL}_{I}(R) \mid \forall j \in I \setminus S, \quad \forall i \in I, \quad g_{i j} = \delta_{i j} \land g_{j i} = \delta_{j i} \}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.blockSubgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Outside the rows and columns of $S$ such a matrix agrees with the identity. The group $B_{S}$ is a copy of the special linear group of the set $S$.

**Definition 1.3 (Level subgroups).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall d \in R, \quad \Gamma(d) = \{ g \in \operatorname{SL}_{I}(R) \mid \forall i, j \in I, \quad d \mid g_{i j} - \delta_{i j} \}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.congruenceSubgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the group of matrices congruent to the identity modulo $d$. It is a normal subgroup, because it is the kernel of the reduction modulo $d$.

**Definition 1.4 (Pairs of signs).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall i, j \in I, \quad i \neq j \implies D_{i j} \in \operatorname{SL}_{I}(R) \land \forall k, l \in I, \quad (D_{i j})_{k l} = \begin{cases} -\delta_{k l} & k = i \lor k = j \\ \delta_{k l} & \operatorname{else} \end{cases}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.signPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix is diagonal, with $-1$ at the positions $i$ and $j$. It has determinant one and is congruent to the identity modulo $2$.

**Definition 1.5 (Admissible functionals).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall H \leq \operatorname{SL}_{I}(R), \quad \forall v \in R^{I}, \quad \operatorname{Rows}_{H}(v) = \{ w \in R^{I} \mid w \cdot v = 0 \land S(v, w) \in H \}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shearRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For fixed $v$ the matrices $S(v, w)$ multiply by adding the vectors $w$. The set is therefore an additive group.

**Definition 1.6 (Admissible vectors).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall H \leq \operatorname{SL}_{I}(R), \quad \forall w \in R^{I}, \quad \operatorname{Columns}_{H}(w) = \{ v \in R^{I} \mid w \cdot v = 0 \land S(v, w) \in H \}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shearColumns` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the same construction with the roles of the two vectors exchanged. It is an additive group as well.

**Theorem 1.7 (The action on vectors).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall v, w, x \in R^{I}, \quad w \cdot v = 0 \implies S(v, w) x = x + (w \cdot x) v$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shear_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix moves every vector along $v$, by an amount given by the functional $w$. The formula follows by expanding $(1 + v w^{T}) x$.

**Theorem 1.8 (Unimodular vectors stay unimodular).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall g \in \operatorname{SL}_{I}(R), \quad \forall y \in R^{I}, \quad (\exists w \in R^{I}, \quad w \cdot y = 1) \implies \exists w \in R^{I}, \quad w \cdot (g y) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.exists_dual_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If $w \cdot y = 1$, then the vector $w^{T} g^{-1}$ pairs to $1$ with $g y$. Over the integers the condition says that the entries of $y$ have no common divisor except $1$ and $-1$.

**Theorem 1.9 (Generators inside a block).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall S \subseteq I, \quad \forall i, j \in S, \quad i \neq j \implies (\forall d, r \in R, \quad d \mid r \implies E_{i j}(r) \in B_{S} \land E_{i j}(r) \in \Gamma(d)) \land D_{i j} \in B_{S} \land D_{i j} \in \Gamma(2)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.generator_mem_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both kinds of matrices change only rows and columns of $S$, and they differ from the identity by multiples of $d$ and of $2$ respectively.

**Theorem 1.10 (Reduction to single columns).**

$$\forall I \operatorname{finite}, \quad \forall R \operatorname{ring}, \quad \forall d \in R, \quad \forall H \leq \operatorname{SL}_{I}(R), \quad \forall S \subseteq I, \quad (\forall i, j \in S, \quad i \neq j \implies \forall r \in R, \quad d \mid r \implies E_{i j}(r) \in H) \land (\forall P \subseteq S, \quad 2 \leq \lvert P \rvert \implies \forall c \in P, \quad \forall y \in R^{I}, \quad (\forall j \in I \setminus P, \quad y_{j} = 0) \land (\exists w \in R^{I}, \quad w \cdot y = 1) \land (\forall i \in I, \quad d \mid y_{i} - \delta_{i c}) \implies \exists h \in H, \quad h \in B_{P} \land h \in \Gamma(d) \land h y = e_{c}) \implies \forall g \in B_{S}, \quad g \in \Gamma(d) \implies g \in H$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.block_inf_congruence_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first hypothesis provides the transvections of the block that are congruent to the identity modulo $d$. The second one says that inside every smaller block $P$ a unimodular column congruent to $e_{c}$ can be moved to $e_{c}$ by elements of $H$ of the same kind. The conclusion is that $H$ contains the complete level subgroup of the block.

The proof is an induction on the size of $S$. An element of $H$ moves the column $c$ of a given matrix to $e_{c}$. Transvections then clear the row $c$, and the matrix that remains lies in the block of the smaller set.

**Theorem 1.11 (Even operations reduce a column to its parities).**

$$\forall I \operatorname{finite}, \quad \forall S \subseteq I, \quad 2 \leq \lvert S \rvert \implies \forall H \leq \operatorname{SL}_{I}(\mathbb{Z}), \quad (\forall i, j \in S, \quad i \neq j \implies E_{i j}(2) \in H \land D_{i j} \in H) \implies \forall y \in \mathbb{Z}^{I}, \quad (\forall j \in I \setminus S, \quad y_{j} = 0) \land (\exists w \in \mathbb{Z}^{I}, \quad w \cdot y = 1) \implies \exists h \in H, \quad h \in B_{S} \land h \in \Gamma(2) \land \forall i \in I, \quad (h y)_{i} = y_{i} \operatorname{mod} 2$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.exists_move_to_odd_indicator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here $y_{i} \operatorname{mod} 2$ is $0$ or $1$. For example the column $(5, 8)$ is moved to $(1, 0)$, and $(3, 5)$ is moved to $(1, 1)$. Since even operations preserve parities, this is the simplest form that can be expected.

Division with an even quotient makes the absolute value of an entry at most equal to that of the divisor. Repeating this, one reaches a column whose nonzero entries all have the same absolute value. Coprimality makes that value $1$, and the signs are corrected with the matrices $D_{i j}$ and with even transvections. A set $S$ with one element has to be excluded, because then $B_{S}$ is trivial and the entry $-1$ cannot be changed to $1$.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.blockSubgroup`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.block_inf_congruence_le`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.congruenceSubgroup`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.exists_dual_mulVec`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.exists_move_to_odd_indicator`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.generator_mem_block`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shear`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shearColumns`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shearRows`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.shear_mulVec`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CornerSteps/EvenColumnReduction.signPair`
