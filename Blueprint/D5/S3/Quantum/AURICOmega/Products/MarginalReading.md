# Marginal readings of quaternion cells

## Abstract

Marginal readings of N unit-quaternion cells: the expansion in the 2^N flip configurations and the least value.

**Definition 1.1 (Marginal reading of N cells).**

$$\kappa(g x h,g y h) = \kappa(x,y),\quad 0 \le \sum_{i}\sum_{j} c_{i}c_{j} \kappa(p_{i},p_{j}),\quad \kappa(1,1[a \mapsto v]) = k(1,v),\quad k(u,v) = \frac{1 + \langle u, v \rangle}{2}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReading.IsMarginalReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A configuration assigns a unit quaternion to each of N cells. A marginal reading is a real function kappa of two configurations with three properties. Its value does not change when both configurations are multiplied cellwise by the same configuration g on the left and the same configuration h on the right. Every finite Gram form sum_i sum_j c_i c_j kappa(p_i, p_j), for any number of points p_i and real coefficients c_i, is nonnegative. At the base point, the configuration 1 and the configuration 1[a -> v] that is v in cell a and 1 elsewhere read as the single-cell reading k(1, v), where k(u, v) = (1 + inner(u, v))/2. With translation invariance this base-point condition gives the same identity for any two configurations that differ in one cell only, as the theorem below states.

Invariance on both sides is needed. For N = 2 the function 1/4 + (inner(x_1, y_1) + inner(x_2, y_2))/4 + inner(x_1 x_2^(-1), y_1 y_2^(-1))/4 is invariant under left translation, has nonnegative Gram forms and satisfies the base-point condition, but it is not invariant under right translation and is not one of the classified readings. With inner(x_1^(-1) x_2, y_1^(-1) y_2)/4 as last term the roles of left and right are exchanged. These examples are checked by hand and are not part of the formal statements.

**Theorem 1.2 (Configurations that differ in one cell).**

$$\operatorname{IsMarginalReading}(\kappa) \implies \forall a \in \operatorname{Fin} N,\ \forall x:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \forall u, v \in \operatorname{unitary}(\mathbb{H}),\ \kappa(x[a \mapsto u],x[a \mapsto v]) = k(u,v)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReading.marginal_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a marginal reading, two configurations that agree outside cell a and take the values u and v in cell a read as k(u, v), whatever the common values of the other cells. Translate both configurations on the left by the inverse of x[a -> u]: they become 1 and 1[a -> u^(-1) v]. The base-point condition gives k(1, u^(-1) v), which equals k(u, v) because left multiplication by a unit quaternion preserves the overlap.

**Definition 1.3 (Flip configuration of a set of cells).**

$$\operatorname{signFlip}(A)_{a} = \begin{cases}-1 & a \in A,\\1 & a \in \operatorname{Fin} N \setminus A\end{cases}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReading.signFlip` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a set A of cells the flip configuration is the unit quaternion -1 on the cells of A and 1 on the other cells. There are 2^N flip configurations.

**Theorem 1.4 (Gram forms indexed by a finite type).**

$$(\forall n \in \mathbb{N},\ \forall p:\operatorname{Fin} n \to X,\ \forall c:\operatorname{Fin} n \to \mathbb{R},\ 0 \le \sum_{i}\sum_{j} c_{i}c_{j} K(p_{i},p_{j})) \implies \forall p:\iota \to X,\ \forall c:\iota \to \mathbb{R},\ 0 \le \sum_{i \in \iota}\sum_{j \in \iota} c_{i}c_{j} K(p_{i},p_{j})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReading.gram_nonneg_of_fintype` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a real kernel on an arbitrary type X and let iota be a finite type. If every Gram form of K indexed by {0, ..., n - 1} is nonnegative, then so is every Gram form of K indexed by iota. The proof enumerates iota by an equivalence with {0, ..., n - 1}, where n is the number of elements of iota, and reindexes both sums. This lets the Gram condition of a marginal reading be applied to points indexed by the sets of cells.

**Theorem 1.5 (Symmetry of a marginal reading).**

$$\operatorname{IsMarginalReading}(\kappa) \implies \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa(x,y) = \kappa(y,x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReading.symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading does not change when its two configurations are exchanged. By left translation kappa(x, y) = kappa(1, q) with q = x^(-1) y, and kappa(y, x) = kappa(1, q^(-1)). In every cell the unit quaternion q_a and its inverse have the same real part, so they are conjugate by a unit quaternion w_a. Translation on both sides shows that kappa(1, q) does not change when q is conjugated cellwise by w. The proof uses only the invariance under two-sided translation, not the Gram forms or the base-point condition.

Invariance on the left alone does not give symmetry. For one cell, let f(x, y) be the i-component of x^(-1) y. It is invariant under left translation, and f(y, x) = -f(x, y), with f(1, i) = 1. This example is checked by hand and is not part of the formal statements.

**Theorem 1.6 (Expansion in the flip configurations).**

$$\operatorname{IsMarginalReading}(\kappa) \implies \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \kappa(x,y) = \sum_{A \subseteq \operatorname{Fin} N} \kappa(1,\operatorname{signFlip}(A)) \prod_{a \in \operatorname{Fin} N} \begin{cases}1 - k(x_{a},y_{a}) & a \in A,\\k(x_{a},y_{a}) & a \in \operatorname{Fin} N \setminus A\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReading.eq_sum_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading of two configurations x and y is the mixture of its 2^N values kappa(1, signFlip(A)), with the weight of A equal to the product of 1 - k(x_a, y_a) over the cells a of A and k(x_a, y_a) over the other cells. The weights are nonnegative and sum to one, so the reading is a convex combination of its flip values.

By translation invariance kappa(x, y) depends only on q = x^(-1) y and is invariant under cellwise conjugation of q. Fix all cells but one cell a. The section of kappa in cell a, together with the marginal condition in that cell, is a one-point extension of the single-cell reading, hence affine in the quaternion coordinates of q_a. Invariance under conjugation leaves only the real part r of q_a, which gives kappa(1, q) = k kappa(1, q[a -> 1]) + (1 - k) kappa(1, q[a -> -1]) with k = (1 + r)/2. Applying this cell after cell gives the expansion over the flip configurations.

**Theorem 1.7 (Least value of a marginal reading).**

$$\operatorname{IsMarginalReading}(\kappa) \implies \operatorname{IsLeast} \{\kappa(x,y) \mid x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})\} \min_{A \subseteq \operatorname{Fin} N} \kappa(1,\operatorname{signFlip}(A))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReading.isLeast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The set of all values of a marginal reading has a least element, the least of the 2^N values kappa(1, signFlip(A)). It is attained at the pair (1, signFlip(A)) of a minimizing set A. Every other value is at least as large because it is a convex combination of the flip values by the expansion above. No hypothesis on N is needed: for N = 0 there is one configuration and one flip value.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.IsMarginalReading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.eq_sum_flip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.gram_nonneg_of_fintype`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.isLeast`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.marginal_update`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.signFlip`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReading.symm`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionReadingOnePointExtension](../QuaternionReadingOnePointExtension.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionTwoPointHomogeneity](../QuaternionTwoPointHomogeneity.md)
- Dependency: [D5/S3/Quantum/AURICOmega/TernaryComparisonProduct](../TernaryComparisonProduct.md)
