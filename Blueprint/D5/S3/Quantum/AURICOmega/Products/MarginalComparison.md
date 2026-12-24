# Ternary comparison structures whose reading is a mixture of cell overlaps

## Abstract

A mixture of products of cell overlaps is the reading of a ternary comparison structure exactly when its weights are nonnegative, its flip values are nonnegative and the flip value is one only at the empty flip.

**Theorem 1.1 (Expansion of a mixture in its flip values).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \operatorname{mixture}_{c}(x,y) = \sum_{A \subseteq \operatorname{Fin} N} \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) \prod_{a \in \operatorname{Fin} N} \begin{cases}1 - k(x_{a},y_{a}) & a \in A,\\k(x_{a},y_{a}) & a \in \operatorname{Fin} N \setminus A\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixture_eq_sum_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real weights c on the sets of cells, not only for fair laws, the mixture of two configurations x and y is the combination of its 2^N flip values mixture_c(1, signFlip(A)), where the coefficient of A is the product of 1 - k(x_a, y_a) over the cells a of A and of k(x_a, y_a) over the other cells, and k(u, v) = (1 + inner(u, v))/2 is the single-cell reading. These coefficients are nonnegative and sum to one, so the mixture is a convex combination of its flip values; in particular it is nonnegative whenever every flip value is.

Write n_a = inner(x_a, y_a). In each cell, n_a = s_a (1 - n_a)/2 + (1 + n_a)/2 with s_a = -1 for a in S and s_a = 1 otherwise, and 1 = (1 - n_a)/2 + (1 + n_a)/2 for the cells outside S. Expanding the product over all cells gives the product of n_a over S as the sum over A of (-1)^|S intersect A| times the coefficient of A. Summing against c(S) collects the flip values.

**Theorem 1.2 (The pairs of configurations that read one).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land \sum_{S \subseteq \operatorname{Fin} N} c(S) = 1 \implies\ \forall x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H}),\ \operatorname{mixture}_{c}(x,y) = 1 \iff\ \exists A \subseteq \operatorname{Fin} N, \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) = 1 \land\ \forall a \in \operatorname{Fin} N, (\exists S \subseteq \operatorname{Fin} N, a \in S \land 0 < c(S)) \implies y_{a} = x_{a} \cdot \operatorname{signFlip}(A)(a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixture_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative weights of total one, two configurations read one exactly when there is a set A of cells whose flip value is one such that, on every cell that lies in some set of positive weight, the second configuration is the first multiplied by the flip configuration of A. Cells that lie in no set of positive weight do not enter the mixture and are unconstrained. If every cell lies in a set of positive weight, as for every fair law with N >= 1, where the sets containing a cell have total weight 1/2, the condition reads y = x signFlip(A).

The difference 1 - mixture_c(x, y) is the sum of c(S) (1 - prod_S n_a), and every term is nonnegative because every overlap of unit quaternions lies between -1 and 1. If the mixture reads one, every set S of positive weight has product of overlaps one, so each cell of S has overlap 1 or -1, which means y_a = x_a or y_a = -x_a. Let A be the set of cells with overlap -1. On every set of positive weight the product of overlaps is then (-1)^|S intersect A|, so the mixture equals the flip value of A, and that value is one. The same computation gives the converse.

Both hypotheses are needed; the following examples are checked by hand and are not part of the formal statement. Without total one: for N = 1 and weight 2 on the cell, the mixture 2 n reads one at overlap n = 1/2, which is neither 1 nor -1. Without nonnegativity: for N = 2 and weights 1, 1 on the two single cells and -1 on the pair, of total one, the mixture n_0 + n_1 - n_0 n_1 reads one at overlaps (1, 0).

**Definition 1.3 (Comparison structure with a mixture as reading).**

Lean statement: `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixtureModel`

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixtureModel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For weights c that are nonnegative, whose flip values are nonnegative and whose flip value is one exactly at the empty flip, the structure on configurations of N unit quaternions takes the cellwise transfer (x, y, z) -> x y^(-1) z and the mixture of c as its reading. Symmetry holds because each overlap is symmetric. Transfer invariance is the invariance of the mixture under simultaneous two-sided translation. The Gram forms are nonnegative because the weights are. Nonnegativity follows from the expansion in the flip values. The flip value of the empty set is the total weight, so the weights have total one; every cell lies in a set of positive weight, since otherwise the flip of that cell alone would have the value of the empty flip; so a pair reads one exactly when y = x signFlip(A) with flip value one, which forces A to be empty and y = x.

**Theorem 1.4 (When a mixture is the reading of a comparison structure).**

$$\forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\exists C \in \operatorname{TernaryComparison}(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})), \operatorname{kappa}(C) = \operatorname{mixture}_{c}) \iff\ (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \land (\forall A \subseteq \operatorname{Fin} N, \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) = 1 \iff A = \emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.exists_ternaryComparison_mixture_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real weights c and every N, including N = 0, the mixture of c is the reading of some ternary comparison structure on configurations of N unit quaternions exactly when the weights are nonnegative, every flip value is nonnegative, and the flip value is one exactly at the empty flip. The forward direction uses only the axioms of the reading, so the criterion does not depend on the transfer; the structure defined above, with the cellwise transfer, is the witness of the backward direction.

If such a structure exists, the Gram form of its reading at the 2^N flip configurations with coefficients (-1)^|T intersect A| equals 4^N c(T), so every weight is nonnegative. Every flip value is a value of the reading, hence nonnegative. A flip value is one exactly when the flip configuration reads one against the configuration of ones, which happens exactly when it equals the configuration of ones, that is, at the empty flip.

For a fair law and N >= 1 the weights are nonnegative, the empty flip has the value of the total weight, which is one, and every flip value is at most the total weight. So for fair laws with N >= 1 the criterion reads: every flip value is nonnegative and every nonempty flip has value below one. This form fails for N = 0: then every nonnegative weight on the empty set is a fair law, there is no nonempty flip, and the weight zero gives the reading zero, which cannot read one on the diagonal. The general condition forces the weight one on the empty set.

Each of the three conditions is independent of the other two; the following examples are checked by hand and are not part of the formal statement. For N = 1, the weights 3/2 on the empty set and -1/2 on the cell have flip values 1 and 2, but the Gram form at the configurations 1 and -1 with coefficients 1 and -1 is 1 + 1 - 2 - 2 = -2. For N = 2, the weights 1/2 on each single cell have flip values 1, 0, 0 and -1 at the empty set, the two single cells and the pair. For N = 2, the tensor law with weight 1/2 on the empty set and on the pair has flip values 1, 0, 0, 1, so the flip value is one at the full flip.

The two-cell joint reading with weight epsilon is the mixture with weights (1 + epsilon)/4 on the empty set and on the pair and (1 - epsilon)/4 on each single cell. Its flip values are 1, 0, 0 and epsilon, so the criterion reads -1 <= epsilon <= 1, 0 <= epsilon and epsilon different from 1, that is 0 <= epsilon < 1. This agrees with the separate two-cell theorem of the repository; the two statements live on different carriers, pairs of unit quaternions and functions on two cells, and the two-cell theorem is not derived formally from this one. These computations are checked by hand and are not part of the formal statement.

For N = 3, the law (1 + n_1 n_2 + n_1 n_3 + n_2 n_3)/4, with weight 1/4 on the empty set and on each pair of cells, is a fair law whose flip values are 0 at every nonempty flip except the full flip, where the value is one. So the mixture is nonnegative, but it reads one at the full flip and is not the reading of a comparison structure; this is checked by hand and is not part of the formal statement.

The third condition has an equivalent form, checked by hand and not part of the formal statement: for nonnegative weights of total one, the flip value of A is one exactly when every set of positive weight meets A in an even number of cells. So the flip value is one only at the empty flip exactly when the sets of positive weight span all sets of cells under symmetric difference.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.exists_ternaryComparison_mixture_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixtureModel`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixture_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalComparison.mixture_eq_sum_flip`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification](MarginalReadingClassification.md)
