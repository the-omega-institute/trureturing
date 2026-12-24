# Code laws: flip values, fairness, rank and rigidity

## Abstract

The uniform law on a linear binary code has flip values 0 and 1, is a fair law exactly when the code covers every cell, and has rank the sum of 4^|S| over the code; conversely, nonnegative weights of total one with nonnegative flip values are such a law exactly when every set of positive weight carries the weight of the empty set.

**Definition 1.1 (The code law of a family of sets of cells).**

$$\operatorname{codeLaw}_{K}(S) = \begin{cases}\frac{1}{\lvert K \rvert} & S \in K,\\0 & \text{otherwise}\end{cases},\quad K \subseteq 2^{\operatorname{Fin} N}, S \subseteq \operatorname{Fin} N$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.codeLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a family K of sets of N cells, the code law puts weight 1/|K| on each member of K and weight zero on every other set. For K empty all weights are zero. The weights are used as the weights c of the mixture mixture_c(x, y), the sum over all sets S of c(S) times the product of the overlaps inner(x_a, y_a) over the cells a of S.

A linear binary code on N cells, viewed as a set of supports, is a family K that contains the empty set and is closed under symmetric difference; the symmetric difference (S minus T) union (T minus S) is the support of the sum of two code words over the field with two elements.

**Theorem 1.2 (The sign of a symmetric difference).**

$$\forall N \in \mathbb{N}, \forall S \subseteq \operatorname{Fin} N, \forall T \subseteq \operatorname{Fin} N, \forall A \subseteq \operatorname{Fin} N, \ (-1)^{\lvert \{a \in (S \setminus T) \cup (T \setminus S) \mid a \in A\} \rvert} = (-1)^{\lvert \{a \in S \mid a \in A\} \rvert} (-1)^{\lvert \{a \in T \mid a \in A\} \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.neg_one_pow_symmDiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed set A of cells the sign (-1)^|S cap A| turns the symmetric difference of two sets into the product of their signs. The sign is the product over the cells of A of -1 on the cells of S and 1 elsewhere; a cell in both S and T contributes (-1)(-1) = 1, which is its contribution to the symmetric difference.

**Theorem 1.3 (The signed sum over a linear code).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies \forall A \subseteq \operatorname{Fin} N, \ \sum_{S \in K} (-1)^{\lvert \{a \in S \mid a \in A\} \rvert} = \begin{cases}\lvert K \rvert & \forall S \in K, \operatorname{Even}(\lvert \{a \in S \mid a \in A\} \rvert),\\0 & \text{otherwise}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.sum_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a family K closed under symmetric difference the signs (-1)^|S cap A| of the members add up to |K| when every member meets A in an even number of cells and to zero otherwise. If some member S_0 meets A in an odd number of cells, the map sending S to the symmetric difference of S and S_0 is an involution of K that changes the sign, so the sum equals its negative. For K empty both sides are zero.

Closure is needed; this example is checked by hand and not part of the formal statement. For two cells and K = {empty set, {0}, {1}} the signs at A = {0} add up to 1 - 1 + 1 = 1.

**Theorem 1.4 (Flip values of a code law).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ \emptyset \in K \implies (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies\ \forall A \subseteq \operatorname{Fin} N, \operatorname{mixture}_{\operatorname{codeLaw}_{K}}(1,\operatorname{signFlip}(A)) = \begin{cases}1 & \forall S \in K, \operatorname{Even}(\lvert \{a \in S \mid a \in A\} \rvert),\\0 & \text{otherwise}\end{cases}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.mixture_one_flip_codeLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a linear code K the flip value of its code law at a set A, the sum over the members S of K of (-1)^|S cap A| divided by |K|, is 1 when every member meets A in an even number of cells and 0 otherwise. This is the previous theorem divided by |K|.

Both hypotheses are needed; these examples are checked by hand and not part of the formal statement. For K empty the flip value is 0 at every A while the condition is vacuously true. For two cells and K = {empty set, {0}, {1}}, which is not closed, the flip value at {0} is (1 - 1 + 1)/3 = 1/3.

**Theorem 1.5 (A code law is fair exactly when the code covers every cell).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \implies (\operatorname{IsFairLaw}(\operatorname{codeLaw}_{K}) \iff \forall a \in \operatorname{Fin} N, \exists S \in K, a \in S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.isFairLaw_codeLaw_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fair law is a family of nonnegative weights in which, for every cell, the sets containing the cell and the sets missing it each carry total weight 1/2. For a family K closed under symmetric difference the code law is a fair law exactly when every cell lies in some member of K. The weights of the sets containing a cell a add up to (1 - f)/2 and those of the sets missing a to (1 + f)/2, where f is the flip value at {a}; when a lies in a member of K, K is nonempty, contains the empty set and f = 0 by the flip values above. Conversely, total weight 1/2 on the sets containing a forces one of them to be a member of K.

The empty set need not be assumed: a nonempty closed family contains it, and for K empty both sides are false when N >= 1 and true when N = 0. Closure is needed, checked by hand and not part of the formal statement: for one cell, K = {{0}} covers the cell but puts weight 1 on the sets containing it.

**Theorem 1.6 (Rank of a code law).**

$$\forall N \in \mathbb{N}, \forall K \subseteq 2^{\operatorname{Fin} N},\ \sum_{S \subseteq \operatorname{Fin} N, 0 < \operatorname{codeLaw}_{K}(S)} 4^{\lvert S \rvert} = \sum_{S \in K} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.rank_codeLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every family K the sets of positive weight under the code law are exactly the members of K, since 1/|K| > 0 whenever K has a member. So the rank of the code law, the sum of 4^|S| over the sets of positive weight, which is the least feature dimension of its mixture, is the sum of 4^|S| over the members of K. No hypothesis on K is needed.

Examples, checked by hand and not part of the formal statement. Cells are numbered from 0 and each code is the set of all symmetric differences of its generators; each covers every cell, so its code law is a fair law with flip values 0 and 1. N = 1: generator {0}; 2 members; rank 5. N = 2: generator {0, 1}; 2 members; rank 17. N = 3: generators {0, 1}, {0, 2}; 4 members; rank 49. N = 4: generators {0, 1}, {0, 2, 3}; 4 members; rank 145. N = 5: generators {0, 1, 4}, {0, 2, 3}; 4 members; rank 385. N = 6: generators {0, 1, 2, 3}, {0, 1, 4, 5}; 4 members; rank 769. N = 7: generators {0, 2, 4, 6}, {1, 2, 5, 6}, {3, 4, 5, 6}; 8 members; rank 1793. N = 8: generators {0, 2, 4, 6, 7}, {1, 2, 5, 6, 7}, {3, 4, 5, 6, 7}; 8 members; rank 4865. Each of these ranks equals the lower bound 1 + 2^(N-1) rankFactor(N) of the page on the rank bound, so for one to eight cells that bound is the least feature dimension of a nonnegative marginal reading.

By the equality case on the page on the rank bound, a fair law with nonnegative flip values that attains the bound is the code law of a linear code with 2^k members whose sizes are fixed there, and the page on simplex-type codes proves that the bound is attained exactly when 2^K - 3 <= N <= 2^K for some K >= 2. For N = 9 the equality case requires 12 = 2^(k + 1), which is impossible, so the bound 1 + 2^8 * 44 = 11265 is not attained. The page on the gap outside the windows proves that the rank for N = 9 is at least 12289, and gives a law with this rank as an example checked by hand and not part of the formal statement. Whether the codes above are the only linear codes with these sizes, up to renaming the cells, is not proved here.

**Theorem 1.7 (A set as heavy as the empty set is a period of the weights).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall S \subseteq \operatorname{Fin} N, c(S) = c(\emptyset) \implies \forall T \subseteq \operatorname{Fin} N, c((S \setminus T) \cup (T \setminus S)) = c(T)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.apply_symmDiff_of_eq_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be weights on the sets of N cells whose flip values mixture_c(1, signFlip(A)), the sums over S of c(S) (-1)^|S cap A|, are all nonnegative. Every set S with c(S) = c(empty set) is a period of c: the symmetric difference of S and any set T has the weight of T. By the weight bounds, c(S) = c(empty set) holds exactly when the flip value vanishes at every A that meets S in an odd number of cells. The sign (-1)^|(S symmetric difference T) cap A| is (-1)^|S cap A| (-1)^|T cap A|, and the first factor is 1 wherever the flip value is not zero. Since 2^N c(T) is the sum over A of (-1)^|T cap A| times the flip value at A, the weights of the symmetric difference and of T agree.

The hypothesis on the flip values is needed; this example is checked by hand and not part of the formal statement. On two cells the weights 1, 1, 0, 1 on the empty set, {0}, {1} and {0, 1} give c({0}) = c(empty set) but c({0, 1}) = 1 and c({1}) = 0; their flip value at {0} is -1.

**Theorem 1.8 (Flat laws with nonnegative flip values are code laws).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land \sum_{S \subseteq \operatorname{Fin} N} c(S) = 1 \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ ((\forall S \subseteq \operatorname{Fin} N, 0 < c(S) \implies c(S) = c(\emptyset)) \iff\ \exists K \subseteq 2^{\operatorname{Fin} N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land c = \operatorname{codeLaw}_{K})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.eq_empty_of_pos_iff_exists_codeLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let c be nonnegative weights of total one on the sets of N cells whose flip values are all nonnegative. Every set of positive weight carries the weight of the empty set exactly when c is the code law of a linear code K, a family containing the empty set and closed under symmetric difference. For the forward direction K is the set of sets of positive weight. The empty set has positive weight because it is the heaviest set and the total is one, every member has weight c(empty set), so c(empty set) = 1/|K|, and K is closed because each member is a period of c by the previous theorem. The converse holds because a code law gives the same weight 1/|K| to every member of K.

Each hypothesis is needed; these examples are checked by hand and not part of the formal statement. On two cells the weights 1/3 on the empty set, {0} and {1} are flat, but their flip value at {0, 1} is -1/3 and their support is not closed. On one cell the weights 3/2 on the empty set and -1/2 on the cell have nonnegative flip values and total one, are flat, and are not a code law. The zero weights have total zero, are flat, have nonnegative flip values and are not a code law.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.apply_symmDiff_of_eq_empty`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.codeLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.eq_empty_of_pos_iff_exists_codeLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.isFairLaw_codeLaw_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.mixture_one_flip_codeLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.neg_one_pow_symmDiff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.rank_codeLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.sum_sign`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingWeightBounds](MarginalReadingWeightBounds.md)
