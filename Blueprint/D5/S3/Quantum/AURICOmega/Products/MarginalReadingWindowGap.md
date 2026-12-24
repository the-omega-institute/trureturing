# A gap above the rank bound outside the windows 2^k - 3 <= N <= 2^k

## Abstract

For N >= 1 cells outside the windows 2^k - 3 <= N <= 2^k with k >= 2, a fair law with nonnegative flip values has rank at least 1 + 2^(N - 1) rankFactor(N) + 4^(floor(N/2) + 1), and every feature map of a nonnegative marginal reading has at least this dimension. For N = 9 this is 12289.

**Theorem 1.1 (Outside the windows the rank exceeds the bound by at least 4^(floor(N/2) + 1)).**

$$\forall N \in \mathbb{N}, 1 \le N \land \neg (\exists k \in \mathbb{N}, 2 \le k \land 2^{k} \le N + 3 \land N \le 2^{k}) \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 4^{\lfloor N/2\rfloor + 1} \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap.rank_add_gap_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N >= 1 and suppose that no k >= 2 satisfies 2^k <= N + 3 and N <= 2^k; the first such numbers are N = 9, 10, 11, 12 and then 17, ..., 28. Then the rank of every fair law c on N cells with nonnegative flip values, the sum of 4^|S| over the sets S of positive weight, is at least the bound 1 + 2^(N - 1) rankFactor(N) of the page on the rank bound plus 4^(floor(N/2) + 1). The added term is 2^(N + 2) for even N and 2^(N + 1) for odd N. By the page on simplex-type codes the bound itself is attained exactly at the other N >= 1, so the least rank either equals the bound or exceeds it by at least this term.

Suppose the rank is smaller. By the budget for the excesses on the page on code counting, every set of positive weight with more than N/2 cells then has a tight size, floor(N/2) + 1 or, for N = 1 mod 4, also floor(N/2) + 2, and the deficits c(empty set) - c(S) of these sets sum to less than c(empty set). By the page on deficits, all members of their code span K have positive weight, and the same budget leaves only N/2 and the tight sizes for the nonempty members of K.

Two estimates now fix the sum of 2 |S| - N over the nonempty members S of K. Fairness gives mean set size N/2, and no set is heavier than the empty set, so the sum is at least N. Each cell lies in at most half of the members of K, so the sum is at most N. Hence it equals N. The family K has 2^d members, and either all or exactly half of them have even size. This gives N = 2^d for N = 0 mod 4, N + 2 = 2^(d + 1) for N = 2 mod 4 and N + 1 = 2^d for N = 3 mod 4, all inside a window. For N = 1 mod 4 it gives N + 3 = 2^(d + 1), again inside a window, or all nonempty members of K have floor(N/2) + 2 cells and there are N/3 of them. In this last case the members of K alone contribute 1 + 2^(N - 1) (16 N/3) to the rank, which for N >= 9 is at least the claimed 1 + 2^(N - 1) (5 N + 3).

For N = 9 the theorem gives 11265 + 1024 = 12289 = 1 + 3 * 4^6. Checked by hand and not part of the formal statement: with the cells numbered from 1, the uniform law on the four sets empty, {1, ..., 6}, {4, ..., 9} and {1, 2, 3, 7, 8, 9} attains this value. The family is closed under symmetric difference and covers every cell, so by the page on code laws this is a fair law with flip values 0 and 1 and rank 1 + 3 * 4^6.

The added term is not exact for every N. For N = 10, 11 and 12 the theorem gives 24577, 49153 and 135169, while the least ranks are 24833, 62465 and 139265. These three least ranks are proved on paper only; they are not checked in Lean and not part of the formal statement.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. N = 0 lies in no window, but the law with weight 1 on the empty set, the only set of cells, has rank 1, while the claimed bound would be 1 + 0 + 4 = 5. For N in a window the page on simplex-type codes gives a law whose rank equals the bound without the added term. For N = 9 the law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is fair and has rank 4^5 + 4^4 = 1280, but its flip value at {1, 6} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it is not fair for N >= 1.

**Theorem 1.2 (The same gap for the dimension of a feature map).**

$$\forall N \in \mathbb{N}, 1 \le N \land \neg (\exists k \in \mathbb{N}, 2 \le k \land 2^{k} \le N + 3 \land N \le 2^{k}) \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 4^{\lfloor N/2\rfloor + 1} \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap.rank_add_gap_le_dim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same N, every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + 4^(floor(N/2) + 1). The reading is mixture_c for a fair law c, its flip values are values of the reading and hence nonnegative, and the dimension is at least the rank of c by the page on the feature rank. For nine cells every such feature map has dimension at least 12289.

The hypotheses on N are needed for the reasons given above: the zero reading of N = 0 cells has a feature map of dimension 0, and for N in a window the page on simplex-type codes gives a nonnegative marginal reading with a feature map of dimension 1 + 2^(N - 1) rankFactor(N). Nonnegativity is needed as well; checked by hand and not part of the formal statement, the mixture of the law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is a marginal reading of nine cells with a feature map of dimension 1280 and takes the value -1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap.rank_add_gap_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap.rank_add_gap_le_dim`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting](MarginalReadingCodeCounting.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit](MarginalReadingDeficit.md)
