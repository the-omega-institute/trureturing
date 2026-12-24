# Simplex-type codes and the least rank for 2^k - 3 <= N <= 2^k cells

## Abstract

For every k >= 2 and every number N of cells with 2^k - 3 <= N <= 2^k, a linear binary code built from the subsets of a d-element set attains the rank bound 1 + 2^(N-1) rankFactor(N). The bound is the least feature dimension of a nonnegative marginal reading of N unit-quaternion cells exactly for these N.

**Definition 1.1 (The code word of a set of points).**

$$\operatorname{word}_{f}(u) = \{a \in \operatorname{Fin} N \mid \operatorname{Odd}(\lvert \{i \in u \mid i \in f(a)\} \rvert)\},\quad f:\operatorname{Fin} N \to 2^{\operatorname{Fin} d}, u \subseteq \operatorname{Fin} d$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.word` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A column map f gives each of N cells a subset of {0, ..., d-1}, the column of the cell. The word of a subset u is the set of cells whose column meets u in an odd number of points. In the arguments below it is written S_u.

**Theorem 1.2 (A nonempty set of points is met oddly by 2^(d-1) subsets).**

$$\forall d \in \mathbb{N}, \forall u \subseteq \operatorname{Fin} d, u \neq \emptyset \implies \lvert \{v \subseteq \operatorname{Fin} d \mid \operatorname{Odd}(\lvert \{i \in u \mid i \in v\} \rvert)\} \rvert = 2^{d - 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.card_odd_meet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a point i of u. Adding i to a subset v that misses it, or removing i from a subset v that contains it, changes the parity of |u cap v|. This is an involution on the subsets of {0, ..., d-1}, so as many subsets meet u in an odd number of points as in an even number. There are 2^d subsets, hence 2^(d-1) of each kind.

The set u must be nonempty; this is checked by hand and not part of the formal statement. Every subset meets the empty set in 0 points, so the number is 0 for u empty.

**Theorem 1.3 (The code of a column map with at most two sizes of nonempty words).**

$$\forall N, d \in \mathbb{N}, \forall f:\operatorname{Fin} N \to 2^{\operatorname{Fin} d},\ (\forall a \in \operatorname{Fin} N, f(a) \neq \emptyset) \implies (\forall i \in \operatorname{Fin} d, \exists a \in \operatorname{Fin} N, f(a) = \{i\}) \implies\ \forall v_{0} \subseteq \operatorname{Fin} d, v_{0} \neq \emptyset \implies \forall A, B \in \mathbb{N}, (\forall u \subseteq \operatorname{Fin} d, u \neq \emptyset \implies \lvert \operatorname{word}_{f}(u) \rvert = \begin{cases}A & \operatorname{Odd}(\lvert \{i \in u \mid i \in v_{0}\} \rvert),\\B & \text{otherwise}\end{cases}) \implies\ \exists K \subseteq 2^{\operatorname{Fin} N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land\ (\forall a \in \operatorname{Fin} N, \exists S \in K, a \in S) \land \sum_{S \in K} 4^{\lvert S \rvert} = 1 + 2^{d - 1} 4^{A} + (2^{d - 1} - 1) 4^{B}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.exists_code_of_column` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f be a column map without empty columns in which every singleton is a column, and let v_0 be a nonempty subset of {0, ..., d-1}. Suppose the word of every nonempty u has A cells if |u cap v_0| is odd and B cells if it is even. Then the family K of all words contains the empty set, is closed under symmetric difference and covers every cell, and the sum of 4^|S| over K is 1 + 2^(d-1) 4^A + (2^(d-1) - 1) 4^B.

The word of the empty set is empty, and the symmetric difference of the words of u and w is the word of the symmetric difference of u and w. A cell lies in the word of a singleton inside its column. If u and w are different, take a point i in exactly one of them; the cell with column {i} lies in exactly one of the two words. So the words are different. By the previous theorem 2^(d-1) sets u meet v_0 in an odd number of points; the remaining 2^(d-1) - 1 nonempty sets meet it in an even number.

Each hypothesis on f and v_0 is needed; these examples are checked by hand and not part of the formal statement. For d = 1, two cells with the columns {0} and empty, v_0 = {0} and A = B = 1 the formula gives 5, but a covering code on two cells has sum at least 17. For d = 2, one cell with the column {0}, v_0 = {0}, A = 1 and B = 0 the formula gives 10, but the only sums on one cell are 1 and 5. For d = 1, one cell with the column {0}, v_0 empty, A = 0 and B = 1 the formula gives 2.

**Theorem 1.4 (Codes attaining the rank bound for 2^k - 3 <= N <= 2^k cells).**

$$\forall k, N \in \mathbb{N}, 2 \le k \implies 2^{k} \le N + 3 \implies N \le 2^{k} \implies\ \exists K \subseteq 2^{\operatorname{Fin} N}, \emptyset \in K \land (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land\ (\forall a \in \operatorname{Fin} N, \exists S \in K, a \in S) \land \sum_{S \in K} 4^{\lvert S \rvert} = 1 + 2^{N - 1} \operatorname{rankFactor}(N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.exists_code_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here rankFactor(N) is 5N - 2 for N = 0 mod 4, 5N - 1 for N = 1 mod 4 and 4N otherwise, as defined in the module on the rank bound, and the symmetric difference (S minus T) union (T minus S) is the support of the sum of two code words over the field with two elements. The proof is a single construction for every k.

A column map f sends each cell a to a subset f(a) of {0, ..., d-1}. For every subset u of {0, ..., d-1} let S_u be the set of cells a with |u cap f(a)| odd, and let K be the family of all S_u. Then S_u for u empty is empty and the symmetric difference of S_u and S_w is S_v for v the symmetric difference of u and w, so K is a linear code. If no column is empty, every cell lies in S_u for u a singleton inside its column; if every singleton is a column, distinct u give distinct S_u. For u nonempty exactly 2^(d-1) subsets v of {0, ..., d-1} meet u in an odd number of points, which determines |S_u| from the number of cells with each column.

Let d >= 1, M = 2^d - 1, h = 2^(d-1), and enumerate the subsets of {0, ..., d-1} as col(0), ..., col(2^d - 1) with col(0) empty. For N = M + r with r = 0, 1, M - 1 or M, cell a < N takes the column col(a mod M + 1), so every nonempty subset is a column once or twice. The four cases, with the sizes of the 2^d - 1 nonempty code words: N = 2^d - 1, every nonempty column once, all words of size h, rank 1 + N 2^(N+1). N = 2^d, one column v_0 twice, h words of size h + 1 and h - 1 words of size h, rank 1 + 2^(N-1) (5N - 2). N = 2^(d+1) - 2, every nonempty column twice, all words of size 2h, rank 1 + N 2^(N+1). N = 2^(d+1) - 3, every nonempty column twice except one column v_0 once, h words of size 2h - 1 and h - 1 words of size 2h, rank 1 + 2^(N-1) (5N - 1). The words of the larger or smaller size are those S_u with |u cap v_0| odd. The residue of N mod 4 is 3 and 0 in the first two cases for d >= 2, and 2 and 1 in the last two cases for every d >= 1, so each rank equals 1 + 2^(N-1) rankFactor(N). The window 2^k - 3 <= N <= 2^k is covered by d = k - 1 for its two lower values and by d = k for its two upper values.

For example N = 13, 14, 15 and 16 give the ranks 1 + 2^12 * 64, 1 + 2^13 * 56, 1 + 2^14 * 60 and 1 + 2^15 * 78.

**Theorem 1.5 (The rank bound is the least feature dimension exactly for 2^k - 3 <= N <= 2^k cells).**

$$\forall N \in \mathbb{N},\ \operatorname{IsLeast} \{r \in \mathbb{N} \mid \exists \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \land \exists \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r}, \forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle\} (1 + 2^{N - 1} \operatorname{rankFactor}(N))\ \iff \exists k \in \mathbb{N}, 2 \le k \land 2^{k} \le N + 3 \land N \le 2^{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.isLeast_feature_dim_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number 1 + 2^(N-1) rankFactor(N) is the least dimension of a real Euclidean space carrying a feature map of some nonnegative marginal reading of N unit-quaternion cells exactly when 2^k - 3 <= N <= 2^k for some k >= 2. Every feature map of a nonnegative marginal reading of N >= 1 cells has at least this dimension by the rank bound, so for every other N >= 1 no such feature map has this dimension and the least dimension is larger. For N = 0 the zero reading has a feature map of dimension 0, the number is 1, and no k qualifies.

If N lies in such a window, the uniform law on the code above is a fair law because the code covers every cell, so its mixture is a marginal reading. Its flip values are 0 or 1, hence nonnegative, and the least value of a marginal reading is its least flip value, so the reading is nonnegative everywhere. Its least feature dimension is its rank, the sum of 4^|S| over the code, which equals the bound.

Conversely, let N >= 1 and let a nonnegative marginal reading have a feature map of this dimension. The reading is the mixture of a fair law with nonnegative flip values, and its least feature dimension is the rank of that law, so the rank equals the bound. The equality case of the rank bound then gives a k with N = 2^k if N = 0 mod 4, N + 3 = 2^(k+1) if N = 1 mod 4, N + 2 = 2^(k+1) if N = 2 mod 4 and N + 1 = 2^k if N = 3 mod 4. The exponents too small for a window are excluded by N >= 1 and the residue of N, so N lies in a window.

For N = 9, the first number of cells outside the windows, the bound is 1 + 2^8 * 44 = 11265. The page on the gap outside the windows proves that the rank is then at least 11265 + 4^5 = 12289. Checked by hand and not part of the formal statement: this value 12289 = 1 + 3 * 4^6 is attained by the uniform law on the four sets empty, {1, ..., 6}, {1, 2, 3, 7, 8, 9}, {4, ..., 9}.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.card_odd_meet`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.exists_code_of_column`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.exists_code_rank_eq`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.isLeast_feature_dim_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes.word`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws](MarginalReadingCodeLaws.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingRankBound](MarginalReadingRankBound.md)
