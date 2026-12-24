# Least feature rank of nonnegative marginal readings

## Abstract

Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion cells has dimension at least 1 + 16 C(N, 2); this bound is the least dimension exactly for two and three cells, where it is 17 and 49 and is attained by one reading each.

**Theorem 1.1 (A lower bound on the rank from one set of positive weight).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall T \subseteq \operatorname{Fin} N, (\exists a \in T) \land 0 < c(T) \implies\ 1 + 4^{\lvert T \rvert} + 16 (\operatorname{C}(N, 2) - \operatorname{C}(\lvert T \rvert, 2)) \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.add_sixteen_mul_choose_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading of N unit-quaternion cells is mixture_c for a unique fair law c, and it is nonnegative everywhere exactly when its flip values mixture_c(1, signFlip(A)) are nonnegative. For nonnegative weights the least dimension of a real Euclidean space carrying a feature map of mixture_c is the rank of c, the sum of 4^|S| over the sets S of positive weight. This page bounds the rank of nonnegative marginal readings, using the bounds on the weights of laws with nonnegative flip values: the empty set has positive weight, some set of positive weight contains more than half of the cells, and the flip value of a pair of cells is 4 w - 1 for a fair law, where w is the weight of the sets containing both cells.

Why ask for nonnegative values. The reading of a ternary comparison structure is nonnegative, so a reading used as a comparison reading must be. Without this condition smaller ranks occur: for two cells, the fair law with weight 1/2 on each single cell has rank 4 + 4 = 8 and the flip value -1 at the set of both cells.

Here C(n, 2) = n (n - 1)/2 is the number of pairs of n cells, and the difference is a difference of natural numbers; it is never truncated, since |T| <= N. For a fair law with nonnegative flip values and a nonempty set T of positive weight, the rank is at least 1 + 4^|T| + 16 (C(N, 2) - C(|T|, 2)).

The empty set has positive weight and contributes 1 to the rank, and T contributes 4^|T|. Every pair of cells lies in a set of positive weight, by the pair formula of the weight bounds. The pairs inside T are C(|T|, 2) of them; the remaining C(N, 2) - C(|T|, 2) pairs lie in the other nonempty sets of positive weight, and a set of k cells contains C(k, 2) pairs while contributing 4^k >= 16 C(k, 2) to the rank.

Checked by hand and not part of the formal statement: taking for T a set of positive weight with more than N/2 cells, the bound grows at least like 4^(floor(N/2) + 1), much faster than 16 C(N, 2). For four cells it gives rank >= 1 + 64 + 16 * 3 = 113 when |T| = 3 and rank >= 257 when |T| = 4.

**Theorem 1.2 (The general bound 1 + 16 C(N, 2) and its equality case).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land 0 < N \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 1 + 16 \operatorname{C}(N, 2) \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \land\ (\sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} = 1 + 16 \operatorname{C}(N, 2) \implies N = 2 \lor N = 3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fair law on N >= 1 cells with nonnegative flip values, the rank is at least 1 + 16 C(N, 2) = 1 + 8 N (N - 1), and equality is possible only for two or three cells. Take a set T of positive weight with more than N/2 cells. Since 4^k >= 16 C(k, 2) for every k, the bound from T is at least 1 + 16 C(N, 2). The inequality 4^k >= 16 C(k, 2) is strict unless k = 2, and |T| = 2 together with N < 2 |T| <= 2 N leaves only N = 2 and N = 3. Checked by hand and not part of the formal statement: for N = 1 the bound by the set {0} gives rank at least 5.

In words, checked by hand and not part of the formal statement: every pair of cells must lie in a set of positive weight, the cheapest way to cover a pair is a two-cell set of cost 16, and a law cannot consist of the empty set and pairs alone once N >= 4, since its mean size would then be below N/2.

**Theorem 1.3 (Two cells: rank 17 only for the tensor law).**

$$\forall c:2^{\operatorname{Fin} 2} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} 2, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ (\sum_{S \subseteq \operatorname{Fin} 2, 0 < c(S)} 4^{\lvert S \rvert} = 17 \iff c = (S \mapsto \begin{cases}\frac{1}{2} & \operatorname{Even}(\lvert S \rvert),\\0 & \text{otherwise}\end{cases}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_seventeen_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law on two cells with nonnegative flip values has rank 17 exactly when it is the tensor law, with weight 1/2 on the empty set and on the set of both cells. Both of these sets have positive weight, the first because c(empty set) >= 1/4 and the second because the pair flip value is 4 c({0, 1}) - 1 >= 0, so the rank is 17 + 4 [c({0}) > 0] + 4 [c({1}) > 0]. Rank 17 forces the single cells to weight zero, and fairness then gives the tensor law.

**Theorem 1.4 (Three cells: rank 49 only for the even law).**

$$\forall c:2^{\operatorname{Fin} 3} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} 3, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ (\sum_{S \subseteq \operatorname{Fin} 3, 0 < c(S)} 4^{\lvert S \rvert} = 49 \iff c = (S \mapsto \begin{cases}\frac{1}{4} & \operatorname{Even}(\lvert S \rvert),\\0 & \text{otherwise}\end{cases}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_fortyNine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law on three cells with nonnegative flip values has rank 49 exactly when it is the even law, with weight 1/4 on the empty set and on each of the three pairs. If the set of all three cells had positive weight, the rank would be at least 1 + 64. Otherwise every pair carries weight at least 1/4 by the pair formula, so the rank is 49 plus 4 for each single cell of positive weight. Rank 49 forces the single cells to weight zero, and the three fairness equations then give weight 1/4 to each pair and to the empty set.

**Theorem 1.5 (Every feature map has dimension at least 1 + 16 C(N, 2)).**

$$\forall N \in \mathbb{N}, 0 < N \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 1 + 16 \operatorname{C}(N, 2) \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le_dim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion cells into a real Euclidean space has dimension at least 1 + 16 C(N, 2). The reading is mixture_c for a fair law c, its flip values are its values at the flip configurations and hence nonnegative, and the dimension is at least the rank of c, which is at least 1 + 16 C(N, 2) by the general bound. Checked by hand and not part of the formal statement: for one cell the bound is 1, while the only marginal reading of one cell, the single-cell reading, has least dimension 5.

**Theorem 1.6 (The bound is the least dimension exactly for two and three cells).**

$$\forall N \in \mathbb{N}, 0 < N \implies\ (\operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \kappa, \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \land\ \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle\} (1 + 16 \operatorname{C}(N, 2)) \iff N = 2 \lor N = 3)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.isLeast_feature_dim_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N >= 1 cells, 1 + 16 C(N, 2) is the least dimension of a real Euclidean space carrying a feature map of some nonnegative marginal reading exactly when N = 2 or N = 3. The least dimensions are then 17 for two cells and 49 for three cells. One direction is the equality case of the general bound; the other is given by the tensor law of two cells and the even law of three cells, whose ranks are 17 and 49.

What is not known here. For four or more cells the least dimension is not determined by the formal statements of this module, which give only the lower bound by a set of positive weight. Checked by hand and not part of the formal statement: for four cells the fair law with weight 1/4 on each of the sets empty, {0, 1, 2}, {0, 3} and {1, 2, 3} has flip values 0 and 1 only and rank 1 + 64 + 16 + 64 = 145, and the formal bounds give at least 113, so the least dimension for four cells lies between 113 and 145. An exhaustive search in exact rational arithmetic over all supports of rank at most 145, also a computation that is not part of the formal statement, found no fair law with nonnegative flip values of rank below 145 and exactly six of rank 145, obtained from this one by renaming the cells. The least dimension for five or more cells is open here.

**Theorem 1.7 (Two cells: only the tensor reading has a 17-dimensional feature map).**

$$\forall \kappa:(\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ ((\exists \varphi:(\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{17}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \iff \kappa = \tau_{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_seventeen_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative marginal reading of two unit-quaternion cells has a feature map into 17-dimensional real Euclidean space exactly when it is the tensor reading tau_2(x, y) = (1 + inner(x_0, y_0) inner(x_1, y_1))/2, the mixture of the tensor law. The tensor reading has least dimension 1 + 4^2 = 17.

**Theorem 1.8 (Three cells: only the even reading has a 49-dimensional feature map).**

$$\forall \kappa:(\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ ((\exists \varphi:(\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{49}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \iff\ \kappa = ((x,y) \mapsto \frac{1 + \langle x_{0}, y_{0} \rangle \langle x_{1}, y_{1} \rangle + \langle x_{0}, y_{0} \rangle \langle x_{2}, y_{2} \rangle + \langle x_{1}, y_{1} \rangle \langle x_{2}, y_{2} \rangle}{4}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_fortyNine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative marginal reading of three unit-quaternion cells has a feature map into 49-dimensional real Euclidean space exactly when it is the even reading (1 + p_0 p_1 + p_0 p_2 + p_1 p_2)/4 with p_a = inner(x_a, y_a), the mixture of the even law with weight 1/4 on the empty set and on each pair. Its flip values are 1 at the empty set and at the set of all three cells and 0 elsewhere, so it is nonnegative; checked by hand and not part of the formal statement, it reads one exactly when y = x or y = -x.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.add_sixteen_mul_choose_sub_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_fortyNine_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_seventeen_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.isLeast_feature_dim_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le_dim`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_fortyNine_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_seventeen_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank](MarginalReadingFeatureRank.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds](MarginalReadingWeightBounds.md)
