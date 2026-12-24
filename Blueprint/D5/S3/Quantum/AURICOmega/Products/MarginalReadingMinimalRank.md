# Least feature rank of nonnegative marginal readings of two and three cells

## Abstract

A set of positive weight bounds the rank of a fair law with nonnegative flip values from below; for two and three unit-quaternion cells the least ranks 17 and 49 are attained by exactly one law, and only one nonnegative marginal reading has a feature map of that dimension.

**Theorem 1.1 (A lower bound on the rank from one set of positive weight).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall T \subseteq \operatorname{Fin} N, (\exists a \in T) \land 0 < c(T) \implies\ 1 + 4^{\lvert T \rvert} + 16 (\operatorname{C}(N, 2) - \operatorname{C}(\lvert T \rvert, 2)) \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.add_sixteen_mul_choose_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading of N unit-quaternion cells is mixture_c for a unique fair law c, and it is nonnegative everywhere exactly when its flip values mixture_c(1, signFlip(A)) are nonnegative. For nonnegative weights the least dimension of a real Euclidean space carrying a feature map of mixture_c is the rank of c, the sum of 4^|S| over the sets S of positive weight. This page bounds the rank of nonnegative marginal readings, using the bounds on the weights of laws with nonnegative flip values: the empty set has positive weight, some set of positive weight contains more than half of the cells, and the flip value of a pair of cells is 4 w - 1 for a fair law, where w is the weight of the sets containing both cells. The general lower bound 1 + 2^(N - 1) rankFactor(N) on the rank, which is 17 for two cells and 49 for three cells, is proved on the page of the rank bound; this page gives a bound from one set of positive weight and describes the equality cases at two and three cells.

Why ask for nonnegative values. The reading of a ternary comparison structure is nonnegative, so a reading used as a comparison reading must be. Without this condition smaller ranks occur: for two cells, the fair law with weight 1/2 on each single cell has rank 4 + 4 = 8 and the flip value -1 at the set of both cells.

Here C(n, 2) = n (n - 1)/2 is the number of pairs of n cells, and the difference is a difference of natural numbers; it is never truncated, since |T| <= N. For a fair law with nonnegative flip values and a nonempty set T of positive weight, the rank is at least 1 + 4^|T| + 16 (C(N, 2) - C(|T|, 2)).

The empty set has positive weight and contributes 1 to the rank, and T contributes 4^|T|. Every pair of cells lies in a set of positive weight, by the pair formula of the weight bounds. The pairs inside T are C(|T|, 2) of them; the remaining C(N, 2) - C(|T|, 2) pairs lie in the other nonempty sets of positive weight, and a set of k cells contains C(k, 2) pairs while contributing 4^k >= 16 C(k, 2) to the rank.

Checked by hand and not part of the formal statement: taking for T a set of positive weight with more than N/2 cells, the bound grows at least like 4^(floor(N/2) + 1). For four cells it gives rank >= 1 + 64 + 16 * 3 = 113 when |T| = 3 and rank >= 257 when |T| = 4. The general bound of the rank bound page gives 145 for four cells, and the uniform law on the four sets empty, {1, 2}, {1, 3, 4}, {2, 3, 4} is fair, has nonnegative flip values and has rank 1 + 16 + 64 + 64 = 145.

**Theorem 1.2 (Two cells: rank 17 only for the tensor law).**

$$\forall c:2^{\operatorname{Fin} 2} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} 2, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ (\sum_{S \subseteq \operatorname{Fin} 2, 0 < c(S)} 4^{\lvert S \rvert} = 17 \iff c = (S \mapsto \begin{cases}\frac{1}{2} & \operatorname{Even}(\lvert S \rvert),\\0 & \text{otherwise}\end{cases}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_seventeen_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law on two cells with nonnegative flip values has rank 17 exactly when it is the tensor law, with weight 1/2 on the empty set and on the set of both cells. Both of these sets have positive weight, the first because c(empty set) >= 1/4 and the second because the pair flip value is 4 c({0, 1}) - 1 >= 0, so the rank is 17 + 4 [c({0}) > 0] + 4 [c({1}) > 0]. Rank 17 forces the single cells to weight zero, and fairness then gives the tensor law.

**Theorem 1.3 (Three cells: rank 49 only for the even law).**

$$\forall c:2^{\operatorname{Fin} 3} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} 3, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ (\sum_{S \subseteq \operatorname{Fin} 3, 0 < c(S)} 4^{\lvert S \rvert} = 49 \iff c = (S \mapsto \begin{cases}\frac{1}{4} & \operatorname{Even}(\lvert S \rvert),\\0 & \text{otherwise}\end{cases}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_fortyNine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law on three cells with nonnegative flip values has rank 49 exactly when it is the even law, with weight 1/4 on the empty set and on each of the three pairs. If the set of all three cells had positive weight, the rank would be at least 1 + 64. Otherwise every pair carries weight at least 1/4 by the pair formula, so the rank is 49 plus 4 for each single cell of positive weight. Rank 49 forces the single cells to weight zero, and the three fairness equations then give weight 1/4 to each pair and to the empty set.

**Theorem 1.4 (Two cells: only the tensor reading has a 17-dimensional feature map).**

$$\forall \kappa:(\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ ((\exists \varphi:(\operatorname{Fin} 2 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{17}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \iff \kappa = \tau_{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_seventeen_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative marginal reading of two unit-quaternion cells has a feature map into 17-dimensional real Euclidean space exactly when it is the tensor reading tau_2(x, y) = (1 + inner(x_0, y_0) inner(x_1, y_1))/2, the mixture of the tensor law. The tensor reading has least dimension 1 + 4^2 = 17.

**Theorem 1.5 (Three cells: only the even reading has a 49-dimensional feature map).**

$$\forall \kappa:(\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ ((\exists \varphi:(\operatorname{Fin} 3 \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{49}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \iff\ \kappa = ((x,y) \mapsto \frac{1 + \langle x_{0}, y_{0} \rangle \langle x_{1}, y_{1} \rangle + \langle x_{0}, y_{0} \rangle \langle x_{2}, y_{2} \rangle + \langle x_{1}, y_{1} \rangle \langle x_{2}, y_{2} \rangle}{4}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_fortyNine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative marginal reading of three unit-quaternion cells has a feature map into 49-dimensional real Euclidean space exactly when it is the even reading (1 + p_0 p_1 + p_0 p_2 + p_1 p_2)/4 with p_a = inner(x_a, y_a), the mixture of the even law with weight 1/4 on the empty set and on each pair. Its flip values are 1 at the empty set and at the set of all three cells and 0 elsewhere, so it is nonnegative; checked by hand and not part of the formal statement, it reads one exactly when y = x or y = -x.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.add_sixteen_mul_choose_sub_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_fortyNine_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.exists_feature_seventeen_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_fortyNine_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMinimalRank.rank_eq_seventeen_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound](MarginalReadingRankBound.md)
