# Counting in linear codes and a budget for the excess of the rank

## Abstract

In a family of sets of cells closed under symmetric difference each covered cell lies in exactly half of the members, no or half of the members have odd size, and a nonempty one has a power of two members. If the rank of a fair law with nonnegative flip values exceeds the rank bound by at most beta, the excesses 4^|S| c(empty set) - dualWeight(N, |S|) c(S) of the nonempty sets of positive weight sum to at most beta c(empty set).

**Theorem 1.1 (No member or exactly half of the members meet a set in an odd number of cells).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ \forall A \subseteq \operatorname{Fin} N, 2\lvert \{S \in K \mid \operatorname{Odd}(\lvert \{a \in S \mid a \in A\} \rvert)\} \rvert = \begin{cases}\lvert K \rvert & \exists S \in K, \operatorname{Odd}(\lvert \{a \in S \mid a \in A\} \rvert),\\0 & \text{otherwise}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_odd_inter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a family of sets of N cells closed under symmetric difference and let A be any set of cells. If some member S_0 meets A in an odd number of cells, taking the symmetric difference with S_0 is an involution of K that exchanges the members meeting A in an odd number of cells with those meeting it in an even number, so each kind makes up half of K.

Closure is needed; this example is checked by hand and not part of the formal statement. In the family of the sets empty, {0} and {1} on two cells exactly one of the three members meets {0} in an odd number of cells.

**Theorem 1.2 (A covered cell lies in exactly half of the members).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ \forall a \in \operatorname{Fin} N, 2\lvert \{S \in K \mid a \in S\} \rvert = \begin{cases}\lvert K \rvert & \exists S \in K, a \in S,\\0 & \text{otherwise}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the previous theorem for A = {a}: a cell lies in no member of K or in exactly half of the members.

**Theorem 1.3 (The sum of the sizes of the members).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ 2 \sum_{S \in K} \lvert S \rvert = \lvert K \rvert \cdot \lvert \{a \in \operatorname{Fin} N \mid \exists S \in K, a \in S\} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_sum_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Counting the pairs of a cell and a member containing it cell by cell, twice the sum of the sizes is |K| times the number of cells that lie in some member. If K covers all N cells, the mean size of a member is N/2. For example, with the cells of N = 9 numbered from 1, the family of the sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} is closed and covers every cell, and 2 (0 + 6 + 6 + 6) = 36 = 4 * 9.

**Theorem 1.4 (No member or exactly half of the members have odd size).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ 2\lvert \{S \in K \mid \operatorname{Odd}(\lvert S \rvert)\} \rvert = \begin{cases}\lvert K \rvert & \exists S \in K, \operatorname{Odd}(\lvert S \rvert),\\0 & \text{otherwise}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the first theorem for A the set of all cells. Equivalently, all members or exactly half of the members have even size.

**Theorem 1.5 (The members of even size form a closed family).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ \forall S, T \in \{S \in K \mid \operatorname{Even}(\lvert S \rvert)\}, (S \setminus T) \cup (T \setminus S) \in \{S \in K \mid \operatorname{Even}(\lvert S \rvert)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.symmDiff_mem_filter_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If K is closed under symmetric difference, so is the family of its members of even size, because |S| + |T| and the size of the symmetric difference of S and T differ by twice the number of common cells.

**Theorem 1.6 (The number of members is a power of two).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ K \neq \emptyset \implies \exists k \in \mathbb{N}, \lvert K \rvert = 2^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.exists_card_eq_two_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Go through the cells one at a time and keep only the members that miss the cell. The remaining family stays closed, and by the count for a single cell each step keeps all members or exactly half of them. After the last cell only the empty set is left, so |K| is a power of two. The family with no members is closed as well, so K has to be nonempty.

**Definition 1.7 (The comparison weight of a set size).**

$$\operatorname{dualWeight}(N,k) = 2^{N - 1} \operatorname{dualPoly}(N,k),\ \operatorname{dualPoly}(N,k) = \begin{cases}5(2k - N) + 2 (-1)^{k} & N \equiv 0 \pmod{4},\\5(2k - N) + (-1)^{k} & N \equiv 1 \pmod{4},\\4(2k - N) & \text{otherwise}\end{cases},\quad N, k \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An integer attached to the size k of a set of N cells: 2^(N - 1) times the comparison polynomial dualPoly(N, k) = slope(N) (2 k - N) + parityWeight(N) (-1)^k of the module on the rank bound, with slope 5 and parity weight 2 or 1 when N leaves remainder 0 or 1 on division by 4, and slope 4 and parity weight 0 otherwise. The exponent N - 1 is the subtraction of natural numbers, truncated at zero, so the factor is 1 for N = 0. At k = 0 and N >= 1 it is -2^(N - 1) rankFactor(N). For N = 9 it is 2^8 (5 (2 k - 9) + (-1)^k): it takes the values -11264, -1024, 1024, 4096 and 6144 at k = 0, 4, 5, 6 and 7, to be compared with 4^k = 1, 256, 1024, 4096 and 16384.

**Theorem 1.8 (The comparison weight of the empty set).**

$$\forall N \in \mathbb{N}, 1 \le N \implies \operatorname{dualWeight}(N,0) = -2^{N - 1} \operatorname{rankFactor}(N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At size zero the comparison weight is 2^(N - 1) times dualPoly(N, 0) = -rankFactor(N). For N = 0 the weight is 2 while rankFactor(0) = 0, so N >= 1 is needed.

**Theorem 1.9 (The comparison weight is at most 4^k).**

$$\forall N, k \in \mathbb{N}, 1 \le N \implies \operatorname{dualWeight}(N,k) \le 4^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N >= 1 the comparison weight is negative for 2 k < N. For 2 k = N + j with j >= 0, 4^k = 2^(N - 1) 2^(j + 1), and 2^(j + 1) is compared with s j + p (-1)^k, where s is the slope and p the parity weight, directly for j < 4 and by induction for larger j. The case N = 0 is excluded: there the weight at k = 0 is 2 > 1.

**Theorem 1.10 (The tight sizes).**

$$\forall N, k \in \mathbb{N}, 1 \le N \implies\ (\operatorname{dualWeight}(N,k) = 4^{k} \iff k = \lfloor N/2\rfloor + 1 \lor (N \equiv 0 \pmod{4} \land k = \lfloor N/2\rfloor) \lor (N \equiv 1 \pmod{4} \land k = \lfloor N/2\rfloor + 2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

These are the only sizes at which the comparison is an equality: floor(N/2) + 1 for every N >= 1, also N/2 for N = 0 mod 4, and also floor(N/2) + 2 for N = 1 mod 4. For N = 9 they are 5 and 6.

**Theorem 1.11 (The gap at the other sizes above N/2).**

$$\forall N, k \in \mathbb{N}, 1 \le N \land N < 2k \land \operatorname{dualWeight}(N,k) \neq 4^{k} \implies \operatorname{dualWeight}(N,k) + 4^{\lfloor N/2\rfloor + 1} \le 4^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_add_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a size k > N/2 that is not tight, 4^k exceeds the comparison weight by at least 4^(floor(N/2) + 1). The restriction to k > N/2 is needed: for N = 2 and k = 1 the comparison weight is 0, and the gap is 4 instead of 16.

**Theorem 1.12 (The comparison weight below N/2).**

$$\forall N, k \in \mathbb{N}, 2k < N \implies \operatorname{dualWeight}(N,k) \le -4^{\lfloor N/2\rfloor + 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_le_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a size k < N/2 the comparison weight is at most -4^(floor(N/2) + 1). For N = 9 and k = 4 both sides are -1024.

**Theorem 1.13 (The comparison weight above N/2 is nonnegative).**

$$\forall N, k \in \mathbb{N}, N < 2k \implies 0 \le \operatorname{dualWeight}(N,k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 2 k > N the slope term is at least 4 and the parity term at least -2, so the comparison weight is nonnegative; here N = 0 is allowed.

**Theorem 1.14 (The excess of a set of cells is nonnegative).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \forall S \subseteq \operatorname{Fin} N, 0 \le c(S) \land c(S) \le c(\emptyset) \implies 0 \le (4^{\lvert S \rvert} c(\emptyset) - \operatorname{dualWeight}(N,\lvert S \rvert) c(S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.excess_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The excess of a set S is 4^|S| c(empty set) - dualWeight(N, |S|) c(S). It is nonnegative when the weight of S lies between zero and the weight of the empty set, since dualWeight(N, k) <= 4^k. If c(empty set) > 0 and c(S) > 0, it is zero only when the size of S is tight and c(S) = c(empty set).

The excesses are the terms of an exact identity proved in the module on the rank bound as empty_mul_rank_eq. For every fair law c on N >= 1 cells, the weight of the empty set times the rank of c equals the weight of the empty set times 1 + 2^(N - 1) rankFactor(N), plus 2^(N - 1) parityWeight(N) times the flip value at the set of all cells, plus the sum of the excesses of the nonempty sets of positive weight. No sign condition on the flip values is needed for the identity.

An example for N = 9, checked by hand and not part of the formal statement: for the uniform law on the four sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} the rank is 12289, all excesses vanish because 6 is a tight size and all four weights are 1/4, and the flip value is 1 because all sizes are even. After multiplication by 4 the identity reads 12289 = 11265 + 4 * 256.

**Theorem 1.15 (The parity term and the excesses share one budget).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \implies\ \forall \beta \in \mathbb{N}, \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \le 1 + 2^{N - 1} \operatorname{rankFactor}(N) + \beta \implies\ \forall F \subseteq 2^{\operatorname{Fin} N}, (\forall S \in F, 0 < c(S) \land S \neq \emptyset) \implies\ 2^{N - 1} \operatorname{parityWeight}(N) \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) + \sum_{S \in F} (4^{\lvert S \rvert} c(\emptyset) - \operatorname{dualWeight}(N,\lvert S \rvert) c(S)) \le \beta c(\emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.parity_add_sum_excess_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a fair law on N >= 1 cells in which no set is heavier than the empty set and whose rank is at most 1 + 2^(N - 1) rankFactor(N) + beta. For any family F of nonempty sets of positive weight, the parity term 2^(N - 1) parityWeight(N) times the flip value at the set of all cells, plus the excesses of the members of F, is at most beta times the weight of the empty set. If F contains all such sets, the identity above says that the left side is c(empty set) times the difference of the rank and the bound; the excesses of the sets left out are nonnegative. The flip value may be negative here.

**Theorem 1.16 (The total excess is bounded by the excess of the rank).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ \forall \beta \in \mathbb{N}, \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \le 1 + 2^{N - 1} \operatorname{rankFactor}(N) + \beta \implies\ \forall F \subseteq 2^{\operatorname{Fin} N}, (\forall S \in F, 0 < c(S) \land S \neq \emptyset) \implies \sum_{S \in F} (4^{\lvert S \rvert} c(\emptyset) - \operatorname{dualWeight}(N,\lvert S \rvert) c(S)) \le \beta c(\emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.sum_excess_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a fair law on N >= 1 cells in which no set is heavier than the empty set and whose flip value at the set of all cells is nonnegative; both conditions hold when all flip values are nonnegative. If the rank is at most 1 + 2^(N - 1) rankFactor(N) + beta, the excesses of any family F of nonempty sets of positive weight sum to at most beta times the weight of the empty set. The condition on the flip value makes the parity term of the previous theorem nonnegative, so it can be dropped.

**Theorem 1.17 (The excess of one set is bounded by the excess of the rank).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ \forall \beta \in \mathbb{N}, \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \le 1 + 2^{N - 1} \operatorname{rankFactor}(N) + \beta \implies\ \forall S \subseteq \operatorname{Fin} N, 0 < c(S) \land S \neq \emptyset \implies (4^{\lvert S \rvert} c(\emptyset) - \operatorname{dualWeight}(N,\lvert S \rvert) c(S)) \le \beta c(\emptyset)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.excess_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the previous theorem for a family with a single member S.

**Theorem 1.18 (Exclusion of sizes with nonnegative comparison weight).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ \forall \beta \in \mathbb{N}, \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \le 1 + 2^{N - 1} \operatorname{rankFactor}(N) + \beta \implies\ \forall S \subseteq \operatorname{Fin} N, 0 < c(S) \land S \neq \emptyset \land 0 \le \operatorname{dualWeight}(N,\lvert S \rvert) \implies 4^{\lvert S \rvert} - \operatorname{dualWeight}(N,\lvert S \rvert) \le \beta$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.four_pow_sub_dualWeight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a law as in the previous theorem, a nonempty set S of positive weight whose comparison weight is nonnegative satisfies 4^|S| - dualWeight(N, |S|) <= beta, because c(S) <= c(empty set) and c(empty set) > 0. With beta < 4^(floor(N/2) + 1) the gap above leaves only tight sizes among the sets of positive weight with more than N/2 cells.

**Theorem 1.19 (Exclusion of sizes with nonpositive comparison weight).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ \forall \beta \in \mathbb{N}, \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} \le 1 + 2^{N - 1} \operatorname{rankFactor}(N) + \beta \implies\ \forall u \in \mathbb{N}, \forall F \subseteq 2^{\operatorname{Fin} N}, (\forall T \in F, 0 < c(T) \land \operatorname{dualWeight}(N,\lvert T \rvert) = 4^{\lvert T \rvert} \land u \le 4^{\lvert T \rvert}) \implies\ \forall S \subseteq \operatorname{Fin} N, 0 < c(S) \land S \neq \emptyset \land \operatorname{dualWeight}(N,\lvert S \rvert) \le 0 \land c(\emptyset) - c(S) \le \sum_{T \in F} (c(\emptyset) - c(T)) \implies\ 4^{\lvert S \rvert} + \min(-\operatorname{dualWeight}(N,\lvert S \rvert), u) \le \beta$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.four_pow_add_min_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same laws let F be a family of sets of positive weight whose sizes are tight, each with 4^|T| >= u. Let S be a nonempty set of positive weight whose comparison weight is at most zero and whose deficit c(empty set) - c(S) is at most the total deficit of F. Then 4^|S| + min(-dualWeight(N, |S|), u) <= beta.

With m the minimum, the excess of S is at least 4^|S| c(empty set) + m c(S), and the excesses of the members of F, which are 4^|T| times their deficits, sum to at least m (c(empty set) - c(S)). Together they are at least (4^|S| + m) c(empty set), and the bound on the total excess applies to F with S added. By the page on deficits the condition on the deficit holds for every S in the code span of F when all flip values are nonnegative; with u = 4^(floor(N/2) + 1) > beta this excludes nonempty sets of positive weight in the code span with fewer than N/2 cells. The empty set is not excluded.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_add_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_le_neg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_nonneg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.dualWeight_zero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.excess_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.excess_nonneg`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.exists_card_eq_two_pow`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.four_pow_add_min_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.four_pow_sub_dualWeight_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.parity_add_sum_excess_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.sum_excess_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.symmDiff_mem_filter_even`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_mem`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_odd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_card_odd_inter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting.two_mul_sum_card`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound](MarginalReadingRankBound.md)
