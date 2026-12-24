# Repeated simplex codes and the ranks of their laws

## Abstract

The simplex code of dimension d with every cell repeated q >= 1 times has q(2^d - 1) cells, and its uniform law is a fair law with nonnegative flip values and rank 1 + (2^d - 1) 4^(q 2^(d-1)). This is the dimension of a feature map of a nonnegative marginal reading. For three copies and N = 3 * 2^p - 3 cells with p >= 2 the rank is 1 + 2^(N-1) rankFactor(N) + 2^p 2^(N-1), the rank bound plus 2^p 2^(N-1).

**Theorem 1.1 (The repeated simplex code).**

$$\forall d, q, N \in \mathbb{N}, 1 \le q \implies N = q (2^{d} - 1) \implies\ \exists K \subseteq 2^{\operatorname{Fin} N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land\ (\forall a \in \operatorname{Fin} N, \exists S \in K, a \in S) \land \sum_{S \in K} 4^{\lvert S \rvert} = 1 + (2^{d} - 1) 4^{q 2^{d - 1}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_code_rank_eq_repeated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric difference (S minus T) union (T minus S) is the support of the sum of two code words over the field with two elements. So K is a linear binary code on N cells in which every cell lies in some word. The simplex code of dimension d has one cell for each nonempty subset v of {0, ..., d-1} and one word for each subset u, the set of the cells v with |u cap v| odd. The code of the theorem repeats every cell q times.

For d >= 1 the q(2^d - 1) cells are numbered by the pairs of a copy, one of q, and a nonempty subset of {0, ..., d-1}. The column map sends a cell to its subset. No column is empty, and every singleton is a column because q >= 1. For u nonempty exactly 2^(d-1) subsets meet u in an odd number of points, and none of them is empty, so the word of u has q 2^(d-1) cells. The theorem on the code of a column map, on the page on simplex-type codes, with both sizes A and B equal to q 2^(d-1), gives a covering code K with the sum 1 + 2^(d-1) 4^A + (2^(d-1) - 1) 4^A = 1 + (2^d - 1) 4^(q 2^(d-1)). For d = 0 there are no cells, and the family that contains only the empty set has sum 1.

The hypothesis q >= 1 is needed exactly when d >= 1; this is checked by hand and not part of the formal statement. For q = 0 there are no cells, so the sum over any family is at most 1, while the formula gives 2^d. For d = 0 the statement also holds for q = 0.

**Theorem 1.2 (The uniform law on a repeated simplex code).**

$$\forall d, q, N \in \mathbb{N}, 1 \le q \implies N = q (2^{d} - 1) \implies\ \exists K \subseteq 2^{\operatorname{Fin} N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land \operatorname{IsFairLaw}(\operatorname{codeLaw}_{K}) \land\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{\operatorname{codeLaw}_{K}}(1,\operatorname{signFlip}(A))) \land \sum_{S \subseteq \operatorname{Fin} N, 0 < \operatorname{codeLaw}_{K}(S)} 4^{\lvert S \rvert} = 1 + (2^{d} - 1) 4^{q 2^{d - 1}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_codeLaw_rank_eq_repeated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The code law of K puts weight 1/|K| on each member of K and weight zero on every other set of cells. A fair law is a family of nonnegative weights in which, for every cell, the sets containing the cell and the sets missing it each carry total weight 1/2. The flip value at A is the sum over all sets S of the weight of S times (-1)^|S cap A|. The rank is the sum of 4^|S| over the sets S of positive weight.

Take the code K of the previous theorem. By the page on code laws, the law of a closed family is fair exactly when the family covers every cell, the flip values of the law of a linear code are 0 or 1, and the rank of a code law is the sum of 4^|S| over the members of the family.

The hypothesis q >= 1 is needed for the reason given above: for q = 0 the rank is at most 1, and for d >= 1 the formula gives 2^d >= 2.

**Theorem 1.3 (A nonnegative marginal reading with a feature map of this dimension).**

$$\forall d, q, N \in \mathbb{N}, 1 \le q \implies N = q (2^{d} - 1) \implies\ \exists \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \land\ \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{1 + (2^{d} - 1) 4^{q 2^{d - 1}}}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_feature_dim_eq_repeated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q >= 1 and N = q(2^d - 1) some nonnegative marginal reading of N unit-quaternion cells is the inner product of a feature map into the real Euclidean space of dimension 1 + (2^d - 1) 4^(q 2^(d-1)). So this number is an upper bound for the smallest feature dimension that nonnegative marginal readings of N cells reach. The theorem gives existence only; it does not say that the number is that smallest dimension.

The reading is the mixture of the code law of the previous theorem, the sum over all sets S of the weight of S times the product of the overlaps inner(x_a, y_a) over the cells a of S. It is a marginal reading because the law is fair. The least value of a marginal reading is its least flip value, so the reading is nonnegative everywhere. By the page on the feature rank, the mixture of nonnegative weights has a feature map whose dimension is the rank of the weights.

The hypothesis q >= 1 comes from the code law, where it is needed for d >= 1. Checked by hand and not part of the formal statement: for q = 0 there are no cells, every reading is constant, and a constant c >= 0 has a feature map of dimension 1, which can be extended by zeros, so the conclusion here still holds.

**Theorem 1.4 (A fair law of rank 1 + 2^(N-1) rankFactor(N) + 2^p 2^(N-1) for N = 3 * 2^p - 3).**

$$\forall p, N \in \mathbb{N}, 2 \le p \implies N = 3 \cdot 2^{p} - 3 \implies\ \exists c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \land\ \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} = 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 2^{p} 2^{N - 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_rank_eq_triple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here rankFactor(N) is 5N - 2 for N = 0 mod 4, 5N - 1 for N = 1 mod 4 and 4N otherwise, as defined in the module on the rank bound. By that page the rank of a fair law with nonnegative flip values on N >= 1 cells is at least 1 + 2^(N-1) rankFactor(N). The law of the theorem exceeds this bound by 2^p 2^(N-1). The theorem gives one law with this rank; it does not say that no other law has a smaller rank. By the previous theorem the number is also the dimension of a feature map of a nonnegative marginal reading of N cells.

The law is the uniform law on the simplex code of dimension p with every cell repeated three times. It has 3(2^p - 1) = N cells and rank 1 + (2^p - 1) 4^(3 * 2^(p-1)). For p >= 2 write 2^(p-2) = n + 1. Then N = 12n + 9, so N = 1 mod 4 and rankFactor(N) = 5N - 1 = 60n + 44. The nonempty words have 6n + 6 cells, and 4^(6n+6) = 16 * 2^(N-1). Both forms of the rank are therefore equal to 1 + (64n + 48) 2^(N-1).

For p = 2 there are 9 cells and three nonempty words of 6 cells, and the rank is 1 + 3 * 4^6 = 12289. For p = 3 there are 21 cells and seven nonempty words of 12 cells, and the rank is 1 + 7 * 4^12 = 117440513.

The hypothesis p >= 2 is needed; this is checked by hand and not part of the formal statement. For p = 0 there are no cells, the rank is at most 1, and the formula gives 2. For p = 1 there are 3 cells, the repeated code has rank 1 + 4^3 = 65, and the formula gives 57. No other law with nonnegative flip values helps: on three cells the rank 57 requires all three pairs and exactly two singletons, {0} and {1} say. The fairness of each cell then makes the flip value at {0, 1} equal to -2(c({0}) + c({1})), which is negative.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_codeLaw_rank_eq_repeated`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_code_rank_eq_repeated`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_feature_dim_eq_repeated`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex.exists_rank_eq_triple`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes](MarginalReadingSimplexCodes.md)
