# Bounds on the weights of a law with nonnegative flip values

## Abstract

For weights on the sets of N unit-quaternion cells whose flip values are nonnegative, the empty set carries the largest weight, at least 2^(-N) for total weight one; a fair law on N >= 1 cells has total weight one and mean set size N/2, and some set of positive weight has more than N/2 cells.

**Theorem 1.1 (The empty set carries the largest weight).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies \forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.le_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading of N unit-quaternion cells is mixture_c for a unique fair law c: nonnegative weights c(S) on the sets S of cells such that, for every cell, the sets containing it and the sets missing it each carry total weight 1/2. Its values at the flip configurations, mixture_c(1, signFlip(A)), the sum over S of c(S) (-1)^|S cap A|, are its flip values. By the least-value theorem for marginal readings, the least value of the reading is its least flip value, so the reading is nonnegative everywhere exactly when every flip value is nonnegative. This page collects what nonnegative flip values say about the weights; the least feature rank of nonnegative marginal readings is bounded with these facts on a separate page.

For all real weights c with nonnegative flip values, no set of cells carries more weight than the empty set. Neither fairness nor nonnegative weights are assumed. The flip values determine the weights by the inversion 2^N c(S) = sum over A of (-1)^|S cap A| mixture_c(1, signFlip(A)). Subtracting the case S = empty set gives 2^N (c(empty set) - c(S)) as the sum of the flip values with the factors 1 - (-1)^|S cap A|, which are 0 or 2.

The hypothesis is needed; this example is checked by hand and is not part of the formal statement. The fair law on two cells with weight 1/2 on each single cell has c({0}) = 1/2 > 0 = c(empty set) and the flip value -1 at {0, 1}.

**Theorem 1.2 (When a set carries as much weight as the empty set).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall S \subseteq \operatorname{Fin} N, (c(S) = c(\emptyset) \iff \forall A \subseteq \operatorname{Fin} N, \operatorname{Odd}(\lvert \{a \in S \mid a \in A\} \rvert) \implies \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A)) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.eq_empty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under nonnegative flip values, the set S carries the same weight as the empty set exactly when the flip value vanishes at every set A that meets S in an odd number of cells. In the sum above the terms with even intersection vanish and the others are twice a nonnegative flip value, so the sum is zero exactly when each of these flip values is zero. The direction from the vanishing flip values to equal weights holds for all weights; the converse needs the hypothesis (checked by hand and not part of the formal statement: for two cells, flip value 1 at {0} and -1 at {0, 1} give c({0}) = c(empty set)).

For the uniform weights 2^(-N) every flip value except the one at the empty set vanishes, and all weights are equal, as the statement requires.

**Theorem 1.3 (A fair law has total weight one).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \implies \forall a \in \operatorname{Fin} N, \sum_{S \subseteq \operatorname{Fin} N} c(S) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.sum_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law on N cells has total weight one as soon as there is a cell a: the sets containing a and the sets missing a each carry weight 1/2. For N = 0 a fair law is any nonnegative weight on the empty set, so the existence of a cell is needed; this example is checked by hand and is not part of the formal statement.

**Theorem 1.4 (The weight of the empty set is at least 2^(-N)).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\sum_{S \subseteq \operatorname{Fin} N} c(S) = 1) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 1 \le 2^{N} c(\emptyset) \land (2^{N} c(\emptyset) = 1 \iff \forall S \subseteq \operatorname{Fin} N, c(S) = \frac{1}{2^{N}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.one_le_two_pow_mul_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For weights of total one with nonnegative flip values, the empty set carries weight at least 2^(-N), with equality exactly for the uniform weights 2^(-N) on all 2^N sets. Summing c(S) <= c(empty set) over the 2^N sets gives 1 <= 2^N c(empty set); equality forces every inequality to be an equality. Every fair law with N >= 1 has total weight one, split at any cell into the sets that contain it and those that miss it, so a nonnegative marginal reading always gives the empty set positive weight.

Both hypotheses are needed; the examples are checked by hand and are not part of the formal statement. Weight 0 everywhere has nonnegative flip values and c(empty set) = 0. The two-cell law with weight 1/2 on each single cell has total one and c(empty set) = 0, with a negative flip value.

**Theorem 1.5 (The empty set has positive weight).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\sum_{S \subseteq \operatorname{Fin} N} c(S) = 1) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies 0 < c(\emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.empty_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For weights of total one with nonnegative flip values the empty set has positive weight, because 2^N c(empty set) >= 1 by the previous theorem. The two examples given there show that both hypotheses are needed.

**Theorem 1.6 (The mean size of a set is N/2).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall a \in \operatorname{Fin} N, \sum_{S \subseteq \operatorname{Fin} N, a \in S} c(S) = \frac{1}{2}) \implies \sum_{S \subseteq \operatorname{Fin} N} c(S) \lvert S \rvert = \frac{N}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.sum_mul_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the sets containing each cell carry total weight 1/2, in particular for every fair law, the weights times the sizes of the sets add up to N/2. Count the pairs (a, S) with a in S once by sets and once by cells. For a fair law the weights form a probability distribution on the sets, and a set drawn from it has mean size N/2.

**Theorem 1.7 (The flip value of a pair of cells).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \forall a, b \in \operatorname{Fin} N, a \neq b \implies\ \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\{a, b\})) = \sum_{S \subseteq \operatorname{Fin} N} c(S) - 2 \sum_{S \subseteq \operatorname{Fin} N, a \in S} c(S) - 2 \sum_{S \subseteq \operatorname{Fin} N, b \in S} c(S) + 4 \sum_{S \subseteq \operatorname{Fin} N, a \in S \land b \in S} c(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.mixture_one_flip_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real weights and two distinct cells a and b, the sign (-1)^|S cap {a, b}| is the product of 1 - 2 [a in S] and 1 - 2 [b in S]. Expanding the product gives the formula. No hypothesis on the weights is needed.

For a fair law the total weight is one and each single-cell sum is 1/2, so the flip value of the pair is 4 w - 1, where w is the weight of the sets containing both cells. A nonnegative flip value therefore puts weight at least 1/4 on the sets containing any given pair, and in particular some set of positive weight contains both cells. This consequence is used in the proofs of the rank bounds and is not a separate formal statement.

**Theorem 1.8 (Some set of positive weight contains more than half of the cells).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land 0 < N \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \exists S \subseteq \operatorname{Fin} N, 0 < c(S) \land N < 2 \lvert S \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.exists_lt_two_mul_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fair law on N >= 1 cells with nonnegative flip values, some set of positive weight contains more than half of the cells. The weighted mean size is N/2, and the empty set, of size 0, carries positive weight; if every set of positive weight had at most N/2 cells, the mean would be smaller than N/2.

Each hypothesis is needed; the examples are checked by hand and are not part of the formal statement. For N = 0 the only set is the empty set. For two cells, the law with weight 1/2 on each single cell has no set of positive weight with more than one cell, and a negative flip value. For N >= 1 the weight one on the empty set alone is not fair; all its flip values are 1, and its only set of positive weight has no cell.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.empty_pos`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.eq_empty_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.exists_lt_two_mul_card`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.le_empty`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.mixture_one_flip_pair`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.one_le_two_pow_mul_empty`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.sum_eq_one`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds.sum_mul_card`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingClassification](MarginalReadingClassification.md)
