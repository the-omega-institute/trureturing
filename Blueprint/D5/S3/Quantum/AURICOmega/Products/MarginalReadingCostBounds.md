# Lower bounds for the rank by the count and the weight of the large sets

## Abstract

For a fair law in which no set carries more weight than the empty set, the excess of the rank over 1 + 2^(N - 1) rankFactor(N), in units of 2^(N - 1), is bounded from below in two ways: by a multiple of m + 1 - windowModulus(N), where m is the number of large sets, and by a multiple of windowModulus(N) - 1 - X plus a multiple of W, where X and W are the weights of the large and of the small sets relative to the empty set. For N divisible by four in the second way and for odd N in the first way, the flip value at the set of all cells is also assumed to be nonnegative.

**Definition 1.1 (The large sets).**

$$\operatorname{largeSets}(c) = \{S \subseteq \operatorname{Fin} N \mid 0 < c(S) \land N \le 2 \lvert S \rvert\}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let c assign a real weight to every set of the N cells. A set is large if its weight is positive and it has at least N/2 cells. For N >= 1 the empty set is not large.

**Definition 1.2 (The small sets).**

$$\operatorname{smallSets}(c) = \{S \subseteq \operatorname{Fin} N \mid 0 < c(S) \land S \neq \emptyset \land 2 \lvert S \rvert < N\}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A set is small if its weight is positive, it is not empty and it has fewer than N/2 cells. For N >= 1 every set of positive weight is empty, small or large, and only one of the three.

**Definition 1.3 (The relative weight of the large sets).**

$$\operatorname{largeMass}(c) = \sum_{S \in \operatorname{largeSets}(c)} \frac{c(S)}{c(\emptyset)}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The total weight of the large sets divided by the weight of the empty set. It is written X below. In the formal statement a quotient with denominator zero is zero.

**Definition 1.4 (The relative weight of the small sets).**

$$\operatorname{smallMass}(c) = \sum_{S \in \operatorname{smallSets}(c)} \frac{c(S)}{c(\emptyset)}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The total weight of the small sets divided by the weight of the empty set, with the same convention for the quotient. It is written W below.

**Definition 1.5 (The excess of the rank over the rank bound).**

$$\operatorname{rankExcess}(c) = \frac{\sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} - (1 + 2^{N - 1} \operatorname{rankFactor}(N))}{2^{N - 1}}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rankExcess` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rank of c is the sum of 4^|S| over the sets S of positive weight. The excess is the real number by which the rank exceeds 1 + 2^(N - 1) rankFactor(N), in units of 2^(N - 1). By the page on the rank bound it is nonnegative for a fair law with nonnegative flip values on N >= 1 cells. The exponent N - 1 is a subtraction of natural numbers, so it is 0 for N = 0.

**Theorem 1.6 (The rank in terms of the excess).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \ \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} = 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 2^{N - 1} \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the definition of the excess solved for the rank. It holds for arbitrary real weights and turns every lower bound for the excess into one for the rank.

**Theorem 1.7 (A lower bound for the excess as an inequality of natural numbers).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \forall a, b \in \mathbb{N},\ b (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + a 2^{N - 1} \le b \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \iff a \le b \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.add_le_mul_rank_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The left side compares natural numbers, the right side real numbers. For b >= 1 the right side says that the excess is at least a/b. The proof inserts the previous formula for the rank, cancels the common term and divides by 2^(N - 1) > 0. The statement holds for arbitrary real weights.

The lower bound for the rank on the page on 3 * 2^p - 3 cells uses it with a = 2^p and b = 1. The three theorems for the residues of N on the page on the linear gap use it with b = 1, 6 and 72.

**Theorem 1.8 (The relative weight of the small sets is nonnegative).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, 0 \le c(\emptyset) \implies 0 \le \operatorname{smallMass}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallMass_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Small sets have positive weight, so every term of the sum is a quotient of a positive number and a nonnegative number.

The hypothesis is needed; the example is checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 3, weight -1 on the empty set and weight 1 on {1} give W = -1.

**Theorem 1.9 (The relative weight of the large sets is at most their number).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies \operatorname{largeMass}(c) \le \lvert \operatorname{largeSets}(c) \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A large set has positive weight and is not heavier than the empty set. So every term of X is at most 1, and there are as many terms as large sets. By the page on weight bounds the hypothesis holds when all flip values are nonnegative.

The hypothesis is needed; the example is checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 1, weight 1 on the empty set and weight 2 on {1} give one large set and X = 2.

**Theorem 1.10 (Few large sets carry little more weight than a power of two minus one).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall p \in \mathbb{N}, \lvert \operatorname{largeSets}(c) \rvert + 1 < 2 \cdot 2^{p} \implies\ \operatorname{largeMass}(c) \le 2^{p} - 1 + \frac{2^{p}}{2 \cdot 2^{p} - 1 - \lvert \operatorname{largeSets}(c) \rvert} \operatorname{smallMass}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the weights and all flip values be nonnegative. For N >= 1 this is the bound of the page on the mass bound, applied to the family of the large sets. The empty set is not in this family, and the nonempty sets of positive weight outside it are the small sets. For N = 0 there is at most one large set and no small set, and the claim follows from the previous theorem. The bound says that X can exceed 2^p - 1 only if the small sets carry weight, as long as there are fewer than 2^(p + 1) - 1 large sets.

The examples that follow are checked by exact rational arithmetic outside Lean and not part of the formal statement. The number of large sets cannot be allowed to reach 2^(p + 1) - 1. For N = 2 the law with weight 1/4 on each of the four sets has three large sets, X = 3 and W = 0, and for p = 1 the right side is 1. The condition on the flip values is needed. For N = 4 take weight 1/10 on the empty set and on the set of all cells, and weight 2/5 on {1, 2} and on {3, 4}. There are three large sets, X = 9 and W = 0, and the flip value at {1, 3} is -3/5. For p = 2 the right side is 3.

The proof uses that the weights are nonnegative when it averages over families of sets. Whether the inequality holds without this condition is not decided here.

**Theorem 1.11 (Five coefficients that satisfy a condition for every size bound the excess).**

$$\forall N \in \mathbb{N}, 1 \le N \implies \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies\ \forall y_{1}, y_{2}, y_{3}, a, b \in \mathbb{R}, 0 \le y_{2} \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \land\ (\forall k, j \in \mathbb{N}, k \le N \land 2 k = N + j \implies y_{3} \le 2^{j + 1} \land y_{3} + (y_{1} j + y_{2} (-1)^{k} - a) \le 2^{j + 1}) \land\ (\forall k, j \in \mathbb{N}, 1 \le k \land 2 k + j = N \land 0 < j \implies -y_{1} j + y_{2} (-1)^{k} + b \le \frac{2}{2^{j}}) \implies\ y_{3} \lvert \operatorname{largeSets}(c) \rvert + y_{1} N - y_{2} - a \operatorname{largeMass}(c) + b \operatorname{smallMass}(c) - \operatorname{rankFactor}(N) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.le_rankExcess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a fair law on N >= 1 cells in which no set carries more weight than the empty set. This holds when all flip values are nonnegative. In units of 2^(N - 1), a set S contributes 4^|S| = 2^(e + 1) to the rank, where e = 2 |S| - N. The first condition concerns the sizes k <= N with e = j >= 0, the second one the sizes k >= 1 with e = -j < 0. If both hold and y2 times the flip value at the set of all cells is nonnegative, the excess is at least y3 m + y1 N - y2 - a X + b W - rankFactor(N), where m is the number of large sets.

The proof compares both sides set by set. Put x = c(S)/c(empty set), so that 0 < x <= 1 for every set of positive weight. For a large set the first condition gives 2^(e + 1) >= y3 + x (y1 e + y2 (-1)^|S| - a), because the right side is linear in x and the condition is this inequality at x = 0 and x = 1. For a small set the second condition, multiplied by x <= 1, gives 2^(e + 1) >= x (y1 e + y2 (-1)^|S| + b). These inequalities are summed over all sets.

Two facts evaluate the sums. Fairness gives total weight one and mean set size N/2, so the sum of x (2 |S| - N) over all sets is zero, and over the nonempty sets it is N. The flip value at the set of all cells is the sum of c(S) (-1)^|S|. So y2 times the sum of x (-1)^|S| over the nonempty sets is at least -y2. For y2 = 0 the condition on the flip value is empty.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 0 the weight 1 on the empty set has excess 0, but y3 = 2 with the other coefficients zero satisfies both conditions and would give 2. For N = 1 the weight 1 on the empty set is not fair and has excess -4, but y1 = 3, y3 = 1 and zeros would give -1. For N = 2 the law with weight 1/2 on {1} and on {2} is fair, but its sets are heavier than the empty set. Its excess is -9/2, and y1 = 3, y3 = 2 and zeros would give 2. For N = 2 the law with weight 1/2 on the empty set and on {1, 2} has excess 0 and flip value 1 at {1, 2}. The coefficients y1 = 4, y2 = -1, y3 = 2, a = 1 and b = 0 satisfy both conditions, but y2 times the flip value is negative, and they would give 2.

**Theorem 1.12 (A linear function below a power of two).**

$$\forall j \in \mathbb{N}, 5 \le j \implies 12 j + 4 \le 2^{j + 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.twelve_mul_add_four_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

By induction on j, starting from equality at j = 5, where both sides are 64. For j = 4 the inequality fails, since 52 > 32. In the applications this settles the first condition of the general bound above for all j >= 5 at once, because every choice of coefficients below has y1 <= 12. Only finitely many j remain.

**Theorem 1.13 (The factor and the window modulus by the residue of N).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ (N \equiv 0 \pmod{4} \implies \operatorname{rankFactor}(N) = 5 N - 2 \land \operatorname{windowModulus}(N) = N) \land\ (N \equiv 1 \pmod{4} \implies \operatorname{rankFactor}(N) = 5 N - 1 \land 2 \operatorname{windowModulus}(N) = N + 3) \land\ (N \equiv 2 \pmod{4} \implies \operatorname{rankFactor}(N) = 4 N \land 2 \operatorname{windowModulus}(N) = N + 2) \land\ (N \equiv 3 \pmod{4} \implies \operatorname{rankFactor}(N) = 4 N \land \operatorname{windowModulus}(N) = N + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rankFactor_windowModulus_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The definitions of rankFactor on the page on the rank bound and of windowModulus on the page on the mass bound use subtraction and division of natural numbers. For N >= 1 the formulas hold as equations between real numbers. For N = 0 the first formula fails, because rankFactor(0) = 0 and not -2.

**Theorem 1.14 (The count bound for even N).**

$$\forall N \in \mathbb{N}, 1 \le N \land N \equiv 0 \pmod{2} \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies\ 2 (\lvert \operatorname{largeSets}(c) \rvert + 1 - \operatorname{windowModulus}(N)) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.count_bound_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even N >= 1 the excess is at least 2 (m + 1 - windowModulus(N)), where m is the number of large sets. So a law with windowModulus(N) or more large sets has a rank above the rank bound. The proof takes y1 = 3, y3 = 2 and the other coefficients zero in the general bound, so no flip value is needed. The first condition is 3 j + 2 <= 2^(j + 1) for even j, with equality at j = 0 and j = 2. The second one holds because its left side is negative. The bound is 2 m + 3 N - rankFactor(N), and the formulas for the two residues give the claim.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 0 the weight 1 on the empty set has m = 1 and excess 0, and the left side is 4. For N = 2 the weight 1 on the empty set is not fair and has excess -8, and the left side is -2. For N = 2 the fair law with weight 1/2 on {1} and on {2} has sets heavier than the empty set and excess -9/2, and the left side is 2. For odd N the inequality can fail. For N = 5 take weight 1/6 on the empty set and on the five sets of three cyclically consecutive cells. This law is fair, no set is heavier than the empty set, and the flip value at the set of all cells is -2/3. It has m = 5 and excess -4, and the left side is 4.

**Theorem 1.15 (The count bound for odd N).**

$$\forall N \in \mathbb{N}, N \equiv 1 \pmod{2} \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ 4 (\lvert \operatorname{largeSets}(c) \rvert + 1 - \operatorname{windowModulus}(N)) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.count_bound_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd N the factor is 4 instead of 2, and the flip value at the set of all cells is assumed to be nonnegative. For N = 1 mod 4 the proof takes y1 = y2 = 3, y3 = 4 and a = b = 0. The residue fixes the sign: a set with e = 1 has odd size and a set with e = 3 has even size, and the first condition is an equality at both. For N = 3 mod 4 the proof takes y3 = 4 and the other coefficients zero, since a set with more than N/2 cells contributes at least 4. In this case it does not use the flip value.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 2 the law with weight 1/4 on each of the four sets has m = 3 and excess 4, and 4 (3 + 1 - 2) = 8. For N = 5 the weight 1 on the empty set is not fair and has excess -24, and the left side is -12. For N = 5 the fair law with weight 1/2 on {1, 2, 3} and on {4, 5} has flip value 0 at the set of all cells, but its sets are heavier than the empty set. It has m = 1 and excess -305/16, and the left side is -8. The condition on the flip value cannot be dropped either. For N = 5 take weight 1/6 on the empty set and on the five sets of three cyclically consecutive cells. This law is fair, no set is heavier than the empty set, and the flip value at the set of all cells is -2/3. It has m = 5 and excess -4, and the left side is 8.

**Theorem 1.16 (The weight bound for N divisible by four).**

$$\forall N \in \mathbb{N}, N \equiv 0 \pmod{4} \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ \frac{5}{2} (\operatorname{windowModulus}(N) - 1 - \operatorname{largeMass}(c)) + 20 \operatorname{smallMass}(c) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N divisible by 4 the excess is at least (5/2) (windowModulus(N) - 1 - X) + 20 W, if the flip value at the set of all cells is nonnegative. This is useful when the large sets carry less than windowModulus(N) - 1 times the weight of the empty set. For N >= 1 the proof takes y1 = 15/2, y2 = 9/2, y3 = 0, a = 5/2 and b = 20 in the general bound. The sign (-1)^|S| is 1 for e divisible by 4 and -1 for the other even e. The first condition is an equality at e = 0, 2 and 4, the second one at e = -2. For N = 0 there are no small sets, X is nonnegative and the excess is at least -1, so the claim is immediate.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 4 the weight 1 on the empty set is not fair and has excess -18, and the left side is 15/2. For N = 4 the fair law with weight 1/2 on {1, 2} and on {3, 4} has flip value 1 at the set of all cells and excess -113/8. Its empty set has weight zero, so X = W = 0 and the left side is 15/2. For N = 3 the law with weight 1/8 on each of the eight sets has X = 4, W = 3 and excess 19, and the left side is 115/2. The condition on the flip value cannot be dropped. For N = 8 take weight 1/6 on the empty set, on {1, 2, 3, 4} and on the complements of {1, 2, 5}, {3, 4, 6}, {1, 3, 7} and {2, 4, 8}. This law is fair, no set is heavier than the empty set, and the flip value at the set of all cells is -1/3. It has X = 5, W = 0 and excess -4, and the left side is 5.

**Theorem 1.17 (The weight bound for odd N).**

$$\forall N \in \mathbb{N}, N \equiv 1 \pmod{2} \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies\ 2 (\operatorname{windowModulus}(N) - 1 - \operatorname{largeMass}(c)) + 7 \operatorname{smallMass}(c) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd N the excess is at least 2 (windowModulus(N) - 1 - X) + 7 W. The proof takes y1 = 6, y2 = y3 = 0, a = 2 and b = 7, so no flip value is needed. The first condition is 6 j - 2 <= 2^(j + 1) for odd j, with equality at j = 1 and j = 3, and the second one is an equality at j = 1.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 1 the weight 1 on the empty set is not fair and has excess -4, and the left side is 2. For N = 5 the fair law with weight 1/2 on {1, 2, 3} and on {4, 5} has sets heavier than the empty set and excess -305/16. Its empty set has weight zero, so X = W = 0 and the left side is 6. For even N the inequality can fail. For N = 8 take weight 1/6 on the empty set, on {1, 2, 3, 4} and on the complements of {1, 2, 5}, {3, 4, 6}, {1, 3, 7} and {2, 4, 8}. This law is fair, no set is heavier than the empty set, and the flip value at the set of all cells is -1/3. It has X = 5, W = 0 and excess -4, and the left side is 4.

**Theorem 1.18 (The weight bound for N = 2 mod 4).**

$$\forall N \in \mathbb{N}, N \equiv 2 \pmod{4} \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies\ 16 (\operatorname{windowModulus}(N) - 1 - \operatorname{largeMass}(c)) + \frac{49}{2} \operatorname{smallMass}(c) \le \operatorname{rankExcess}(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N = 2 mod 4 the excess is at least 16 (windowModulus(N) - 1 - X) + (49/2) W. The proof takes y1 = 12, y2 = y3 = 0, a = 16 and b = 49/2, so no flip value is needed. The first condition is 12 j - 16 <= 2^(j + 1) for even j, with equality at j = 2 and j = 4, and the second one is an equality at j = 2.

The hypotheses are needed; the examples are checked by exact rational arithmetic outside Lean and not part of the formal statement. For N = 2 the weight 1 on the empty set is not fair and has excess -8, and the left side is 16. For N = 2 the fair law with weight 1/2 on {1} and on {2} has sets heavier than the empty set and excess -9/2. Its empty set has weight zero, so X = 0 and the left side is 16. For N = 4 the law with weight 1/2 on the empty set and on the set of all cells has X = 1, W = 0 and excess 14, and the left side is 32.

The count bounds and the weight bounds work together. If there are many large sets, the count bound applies. If there are few, X is small by the two bounds for X above, unless the small sets carry weight, and the weight bound applies in both cases. The page on the linear gap and the page on 3 * 2^p - 3 cells carry this out.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.add_le_mul_rank_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.count_bound_even`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.count_bound_odd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeMass_le_card`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.largeSets`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.le_rankExcess`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rankExcess`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rankFactor_windowModulus_cast`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.rank_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallMass`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallMass_nonneg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.smallSets`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.twelve_mul_add_four_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_odd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds.weight_bound_zero`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound](MarginalReadingMassBound.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound](MarginalReadingRankBound.md)
