# A lower bound on the rank of a fair law and its equality case

## Abstract

A fair law on N >= 1 unit-quaternion cells in which no set is heavier than the empty set and whose flip value at the set of all cells is nonnegative has rank at least 1 + 2^(N - 1) rankFactor(N); hence every feature map of a nonnegative marginal reading has at least this dimension. With all flip values nonnegative, equality forces the uniform law on a linear binary code with 2^k members, tight set sizes and a fixed relation between N and k.

**Definition 1.1 (The factor of the rank bound).**

$$\operatorname{rankFactor}(N) = \begin{cases}5 N - 2 & N \equiv 0 \pmod{4},\\5 N - 1 & N \equiv 1 \pmod{4},\\4 N & \text{otherwise}\end{cases},\quad N \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rankFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural number N the factor is 5 N - 2 when N is divisible by 4, 5 N - 1 when N leaves remainder 1 on division by 4, and 4 N when it leaves remainder 2 or 3. The subtraction is the subtraction of natural numbers, truncated at zero; this matters only for N = 0, where the factor is 0. For N = 1, ..., 8 the factor is 4, 8, 12, 18, 24, 24, 28 and 38, and the bound 1 + 2^(N - 1) rankFactor(N) of the theorem on the rank of a fair law below takes the values 5, 17, 49, 145, 385, 769, 1793 and 4865.

**Definition 1.2 (The slope of the comparison polynomial).**

$$\operatorname{slope}(N) = \begin{cases}5 & N \equiv 0 \pmod{4} \lor N \equiv 1 \pmod{4},\\4 & \text{otherwise}\end{cases},\quad N \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.slope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The slope is the integer 5 when N leaves remainder 0 or 1 on division by 4, and 4 when it leaves remainder 2 or 3.

**Definition 1.3 (The parity weight of the comparison polynomial).**

$$\operatorname{parityWeight}(N) = \begin{cases}2 & N \equiv 0 \pmod{4},\\1 & N \equiv 1 \pmod{4},\\0 & \text{otherwise}\end{cases},\quad N \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.parityWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parity weight is the integer 2 when N is divisible by 4, 1 when N leaves remainder 1 on division by 4, and 0 otherwise. It is the coefficient of the sign (-1)^k in the comparison polynomial.

**Definition 1.4 (The comparison polynomial).**

$$\operatorname{dualPoly}(N,k) = \operatorname{slope}(N) (2 k - N) + \operatorname{parityWeight}(N) (-1)^{k},\quad N, k \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.dualPoly` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural numbers N and k the comparison polynomial is the integer s (2 k - N) + p (-1)^k with the slope s and the parity weight p of the two previous definitions. The bound on the rank rests on comparing 2^(N - 1) dualPoly(N, k) with the weight 4^k of a set of k cells.

**Theorem 1.5 (The comparison polynomial at the empty set).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \operatorname{dualPoly}(N,0) = -\operatorname{rankFactor}(N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.dualPoly_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N >= 1 the value of the comparison polynomial at k = 0 is p - s N, which is -rankFactor(N) in each residue class of N modulo 4. This is where the factor of the rank bound comes from. For N = 0 the value is 2 while rankFactor(0) = 0, because the subtraction in the definition of rankFactor is truncated.

**Theorem 1.6 (The exact excess of the rank over the bound).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \implies\ c(\emptyset) \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} = c(\emptyset) (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 2^{N - 1} \operatorname{parityWeight}(N) \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N))\ + \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S), S \neq \emptyset} (4^{\lvert S \rvert} c(\emptyset) - 2^{N - 1} \operatorname{dualPoly}(N,\lvert S \rvert) c(S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.empty_mul_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every fair law c on N >= 1 cells, the weight of the empty set times the rank equals the weight of the empty set times 1 + 2^(N - 1) rankFactor(N), plus a multiple of the flip value at the set of all cells, plus one term for each nonempty set S of positive weight. Here dualPoly(N, k) = s (2 k - N) + p (-1)^k is the comparison polynomial with slope s and parity weight p = parityWeight(N). The identity follows by summing dualPoly(N, |S|) c(S) over all sets: the terms s (2 |S| - N) cancel because fairness gives total weight one and mean set size N/2, and the terms with (-1)^|S| add up to the flip value. No sign condition on the flip values is used.

The last sum is nonnegative when no set is heavier than the empty set, because 2^(N - 1) dualPoly(N, k) <= 4^k; the multiple of the flip value is nonnegative when that flip value is.

**Theorem 1.7 (The rank of a fair law is at least 1 + 2^(N - 1) rankFactor(N)).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall S \subseteq \operatorname{Fin} N, c(S) \le c(\emptyset)) \land 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) \implies\ 1 + 2^{N - 1} \operatorname{rankFactor}(N) \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rank_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A marginal reading of N unit-quaternion cells is mixture_c for a unique fair law c, and for nonnegative weights its least feature rank, the least dimension of a real Euclidean space carrying a feature map, is the rank of c: the sum of 4^|S| over the sets S of positive weight. For a fair law on N >= 1 cells the rank is at least 1 + 2^(N - 1) rankFactor(N) as soon as no set carries more weight than the empty set and the flip value mixture_c(1, signFlip(Fin N)) at the set of all cells, the sum over S of c(S) (-1)^|S|, is nonnegative. Only these three facts are used: fairness, which gives total weight one and mean set size N/2; no set heavier than the empty set; and the nonnegative flip value at the set of all cells.

The proof compares 4^k with 2^(N - 1) q(k), where q(k) = s (2 k - N) + p (-1)^k, with slope s = 5 and parity weight p = 2 or 1 when N leaves remainder 0 or 1 on division by 4, and s = 4, p = 0 otherwise; then s N - p = rankFactor(N). The comparison 2^N q(k) <= 2 * 4^k holds for all k: q(k) <= 0 when 2 k < N, and otherwise j = 2 k - N satisfies s j + p (-1)^k <= 2^(j + 1). Since the ratios c(S)/c(empty set) lie between 0 and 1, each set of positive weight contributes at least (c(S)/c(empty set)) 2^(N - 1) q(|S|) to the rank, and the empty set contributes 1, which is that amount plus 1 + 2^(N - 1) rankFactor(N). Summing with the weights c(S)/c(empty set), the terms s (2 |S| - N) cancel because the mean set size is N/2, and the terms p (-1)^|S| add up to p times the flip value at the set of all cells divided by c(empty set), which is nonnegative.

The last two hypotheses cannot both be dropped; this example is checked by hand and not part of the formal statement. The fair law on two cells with weight 1/2 on each single cell has rank 4 + 4 = 8 < 17; the single cells are heavier than the empty set, and the flip value at the set of both cells is -1.

The page on simplex-type codes proves that the bound is the least feature dimension of a nonnegative marginal reading exactly when 2^K - 3 <= N <= 2^K for some K >= 2; this covers N = 1, ..., 8, with the values 5, 17, 49, 145, 385, 769, 1793 and 4865. The next theorem shows that among the fair laws whose flip values are all nonnegative only uniform laws on linear binary codes can attain it. The remarks that follow are checked by hand and not part of the formal statement. Under the two hypotheses of this theorem alone other laws attain the bound: for N = 7 the fair law with weight 1/8 on the empty set and on each of the seven cyclic shifts of {1, 2, 3, 4} among the cells 1, ..., 7 satisfies both and has rank 1793, but these sets are not closed under symmetric difference, and one flip value of the law is -1/2. Since rankFactor(N) >= 4 N, the bound is at least 1 + N 2^(N + 1), and it is at least 1 + 16 C(N, 2), where C(N, 2) = N (N - 1)/2 is the number of pairs of cells.

**Theorem 1.8 (Equality in the rank bound forces a uniform law on a linear code).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \land \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert} = 1 + 2^{N - 1} \operatorname{rankFactor}(N) \implies\ \exists K \subseteq 2^{\operatorname{Fin} N}, \exists k \in \mathbb{N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land c = \operatorname{codeLaw}_{K} \land \lvert K \rvert = 2^{k} \land\ (N \equiv 0 \pmod{4} \lor N \equiv 1 \pmod{4} \implies \operatorname{mixture}_{c}(1,\operatorname{signFlip}(\operatorname{Fin} N)) = 0) \land\ (N \equiv 0 \pmod{4} \implies N = 2^{k}) \land (N \equiv 1 \pmod{4} \implies N + 3 = 2^{k + 1}) \land\ (N \equiv 2 \pmod{4} \implies N + 2 = 2^{k + 1}) \land (N \equiv 3 \pmod{4} \implies N + 1 = 2^{k}) \land\ \forall S \in K, S \neq \emptyset \implies\ (N \equiv 0 \pmod{4} \implies 2\lvert S \rvert = N + 1 - (-1)^{\lvert S \rvert}) \land (N \equiv 1 \pmod{4} \implies 2\lvert S \rvert = N + 2 + (-1)^{\lvert S \rvert}) \land\ (N \equiv 2 \pmod{4} \implies 2\lvert S \rvert = N + 2) \land (N \equiv 3 \pmod{4} \implies 2\lvert S \rvert = N + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.eq_rank_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be a fair law on N >= 1 cells whose flip values are all nonnegative and whose rank equals 1 + 2^(N - 1) rankFactor(N). In the proof of the bound the rank exceeds the bound by a sum of nonnegative gaps, one for each set, plus p times the flip value at the set of all cells times a positive factor, where p is the parity weight of the previous theorem. Equality makes every term zero. A zero gap at a nonempty set of positive weight forces its weight to equal the weight of the empty set and its size k to be one where 2^N q(k) = 2 * 4^k, so every positive weight equals the weight of the empty set and the set sizes are tight; and p > 0 when N leaves remainder 0 or 1 on division by 4, so then the flip value at the set of all cells vanishes. By the rigidity theorem on the page on code laws, c is then the uniform law on a linear code K. Its flip values are 0 and 1 and add up to 2^N c(empty set) = 2^N/|K|, so |K| divides 2^N and |K| = 2^k. Summing the tight sizes against the mean set size N/2 and the vanishing flip value gives the relation between N and k: N = 2^k, N + 3 = 2^(k + 1), N + 2 = 2^(k + 1) or N + 1 = 2^k when N leaves remainder 0, 1, 2 or 3 on division by 4. The size formulas are equations between integers.

In each residue class the relation gives N = 2^K - j with K = k or K = k + 1 and j between 0 and 3, and N >= 1 rules out K < 2, so 2^K - 3 <= N <= 2^K for some K >= 2. The page on simplex-type codes carries out this step and proves that the bound is attained for every such N; in particular it is not attained for N = 9, 10, 11 or 12.

**Theorem 1.9 (Every feature map has dimension at least 1 + 2^(N - 1) rankFactor(N)).**

$$\forall N \in \mathbb{N}, 1 \le N \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 1 + 2^{N - 1} \operatorname{rankFactor}(N) \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rank_lower_bound_dim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feature map of a nonnegative marginal reading of N >= 1 unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N). The reading is mixture_c for a fair law c. Its flip values are its values at the configurations 1 and signFlip(A), hence nonnegative, so no set is heavier than the empty set by the weight bounds, and the flip value at the set of all cells is nonnegative. The dimension is at least the rank of c, which is at least the bound by the previous theorem.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.dualPoly`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.dualPoly_zero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.empty_mul_rank_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.eq_rank_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.parityWeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rankFactor`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rank_lower_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.rank_lower_bound_dim`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound.slope`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws](MarginalReadingCodeLaws.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingFeatureRank](MarginalReadingFeatureRank.md)
