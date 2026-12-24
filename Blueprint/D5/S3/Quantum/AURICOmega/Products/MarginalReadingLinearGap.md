# The gap above the rank bound grows linearly with the distance from the windows

## Abstract

Let d be at most the distance from windowModulus(N) to every power of two. For N >= 1 cells, a fair law with nonnegative flip values has rank at least 1 + 2^(N - 1) rankFactor(N) + K d 2^(N - 1), where K is 1 for N = 0 mod 4, 7/6 for odd N and 49/72 for N = 2 mod 4. The same bounds hold for the dimension of every feature map of a nonnegative marginal reading.

**Theorem 1.1 (The linear gap for N = 0 mod 4).**

$$\forall N \in \mathbb{N}, 1 \le N \land N \equiv 0 \pmod{4} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 1 + 2^{N - 1} \operatorname{rankFactor}(N) + d \cdot 2^{N - 1} \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_mod_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number windowModulus(N) is defined on the page on the mass bound. It is N, (N + 3)/2, (N + 2)/2 or N + 1 for N = 0, 1, 2, 3 mod 4. The number rankFactor(N) is defined on the page on the rank bound. The rank of c is the sum of 4^|S| over the sets S of positive weight.

The hypothesis on d says that d is at most the distance from windowModulus(N) to every power of two. So the largest admissible d is the distance from windowModulus(N) to the nearest power of two. By the page on the mass bound, windowModulus(N) is a power of two exactly when 2^k - 3 <= N <= 2^k for some k >= 2. In these windows d = 0 is the only admissible value, and the theorem gives the rank bound 1 + 2^(N - 1) rankFactor(N) itself. For all other N the value d = 1 is admissible, and the theorem gives a larger bound. For N = 0 mod 4, windowModulus(N) is N.

The proof works with the excess E, which is the rank minus the rank bound, divided by 2^(N - 1). A set of positive weight is large if it has at least N/2 cells, and small if it is nonempty and has fewer. Let m be the number of large sets, and let X and W be the total weights of the large and of the small sets, divided by c(empty set). Write M for windowModulus(N). The page on the cost bounds gives the count bound E >= b1 (m + 1 - M) and the weight bound E >= b (M - 1 - X) + g W. The numbers (b1, b, g) are (2, 5/2, 20) for N = 0 mod 4, (4, 2, 7) for odd N and (2, 16, 49/2) for N = 2 mod 4. They need a fair law in which no set is heavier than the empty set. The count bound for odd N and the weight bound for N = 0 mod 4 also need a nonnegative flip value at the set of all cells. The same page gives X <= m, and X <= P - 1 + P W / (2 P - 1 - m) for every power of two P with m + 1 < 2 P. Only this last bound uses the flip values at all sets. By an equivalence on the same page, an excess of at least K d is the same as the stated inequality for the rank.

For d = 0 the claim E >= 0 is the rank bound. Let d >= 1, let P be the largest power of two with P <= M, and put D = M - P and a = m + 1 - P. The hypothesis on d, used only for P and 2 P, gives d <= D and d <= P - D. If a <= 0, then X <= P - 1 and the weight bound gives E >= b D. If a >= P, the count bound gives E >= b1 (P - D). Now let 0 < a < P. The weight bound, together with X <= m and the bound on X by W, gives E >= b D or E >= b (D - a) + g a (P - a)/P.

Three ranges remain in the second case. For a <= D the last lower bound is at least a weighted mean of b D and g D (P - D)/P, and D (P - D)/P >= d/2. For a > D and 2 a <= P + D, multiply this lower bound by b1 and the count bound E >= b1 (a - D) by b, and add. The terms with a - D cancel, and a (P - a)/P >= d/4, so (b + b1) E >= b1 g d/4. For 2 a > P + D the count bound alone gives E >= b1 d/2. Hence E >= K d for every K >= 0 with 2 K <= b1, K <= b, 2 K <= g and 4 K (b + b1) <= b1 g. The numbers 1, 7/6 and 49/72 are the largest K that these four inequalities allow for the three triples above. The theorems do not say that they are best possible.

The gap has no upper limit. This remark is checked by hand and not part of the formal statement. Let N = 3 * 2^p with p >= 2. Then N = 0 mod 4 and windowModulus(N) = N. The powers of two next to N are 2^(p + 1) and 2^(p + 2), both at distance 2^p, so d = 2^p is admissible. The rank exceeds the rank bound by at least 2^p * 2^(N - 1), that is by N/3 units of size 2^(N - 1).

The page on the gap outside the windows adds 4^(floor(N/2) + 1) instead, which is 8 units of size 2^(N - 1) for even N and 4 units for odd N. Neither result implies the other. The following comparison, with d the distance to the nearest power of two and N outside the windows, is checked by hand and not part of the formal statement. For N = 0 mod 4 the new term is larger when d >= 12, first at N = 44. It is equal when d = 8, as for N = 24, and smaller when d = 4, the only other value. For N = 1 mod 4 it is larger when d >= 4, first at N = 21, and smaller when d = 2, as for N = 9. For N = 2 mod 4 it is larger when d >= 12, first at N = 86, and smaller otherwise. For N = 3 mod 4 it is always larger, because d is then a positive multiple of 4.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. For N = 0 the weight 0 on the empty set is a fair law, since the conditions on the cells are empty. Its rank is 0, while the claimed bound is at least 1. For N = 4 the page on simplex-type codes gives a law whose rank equals the rank bound, so d = 1 fails there. For N = 12 the largest admissible d is 4 and the claimed bound is 118785 + 8192 = 126977. The law with weight 1/2 on {1, ..., 6} and on {7, ..., 12} is fair and has rank 2 * 4^6 = 8192, but its flip value at {1, 7} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it is not fair for N >= 1. The condition N = 0 mod 4 selects the triple (b1, b, g) in the proof. For odd N the next theorem gives more. For N = 2 mod 4 this proof gives only the factor 49/72; whether the factor 1 holds there is not decided here.

**Theorem 1.2 (The linear gap for odd N).**

$$\forall N \in \mathbb{N}, N \equiv 1 \pmod{2} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 6 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 7 d \cdot 2^{N - 1} \le 6 \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd N the rank exceeds the rank bound by at least (7/6) d 2^(N - 1). The statement is multiplied by 6 so that it is an inequality of natural numbers. The number windowModulus(N) is (N + 3)/2 for N = 1 mod 4 and N + 1 for N = 3 mod 4. The proof is the one described above with (b1, b, g) = (4, 2, 7) and K = 7/6.

For N = 21 the number windowModulus(N) is 12 and d = 4 is admissible, so the rank exceeds the rank bound by at least 14/3 units of size 2^20. The page on the gap outside the windows gives 4 units.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. No condition N >= 1 is needed, since an odd N is at least 1. For N = 1 the page on simplex-type codes gives a law whose rank equals the rank bound, so d = 1 fails there. For N = 9 the largest admissible d is 2, and the theorem gives rank at least 11863. The law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is fair and has rank 1280, but its flip value at {1, 6} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it is not fair. For even N this proof gives only the factors 1 and 49/72; whether the factor 7/6 holds there is not decided here.

**Theorem 1.3 (The linear gap for N = 2 mod 4).**

$$\forall N \in \mathbb{N}, N \equiv 2 \pmod{4} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 72 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 49 d \cdot 2^{N - 1} \le 72 \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_mod_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N = 2 mod 4 the rank exceeds the rank bound by at least (49/72) d 2^(N - 1). The statement is multiplied by 72 so that it is an inequality of natural numbers. The number windowModulus(N) is (N + 2)/2. The proof is the one described above with (b1, b, g) = (2, 16, 49/2) and K = 49/72. Here the middle range D < a <= (P + D)/2 determines the factor.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. No condition N >= 1 is needed, since N = 2 mod 4 gives N >= 2. For N = 2 the page on simplex-type codes gives a law whose rank equals the rank bound, so d = 1 fails there. For N = 10 the largest admissible d is 2, and the theorem gives rank at least 21178. The law with weight 1/2 on {1, ..., 5} and on {6, ..., 10} is fair and has rank 2048, but its flip value at {1, 6} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it is not fair. The condition N = 2 mod 4 can be dropped if N >= 1 is assumed; the next theorem is the result.

**Theorem 1.4 (The linear gap for every N >= 1).**

$$\forall N \in \mathbb{N}, 1 \le N \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 72 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 49 d \cdot 2^{N - 1} \le 72 \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every N >= 1 the rank exceeds the rank bound by at least (49/72) d 2^(N - 1). This joins the three theorems above, since 1 and 7/6 are larger than 49/72. For N = 0 mod 4 and for odd N the theorems above are stronger.

All hypotheses are needed. The examples given above for N = 0, for d = 1 in a window, for a negative flip value and for a law that is not fair apply here as well. They are checked by hand and not part of the formal statement.

**Theorem 1.5 (The linear gap for the dimension of a feature map, N = 0 mod 4).**

$$\forall N \in \mathbb{N}, 1 \le N \land N \equiv 0 \pmod{4} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 1 + 2^{N - 1} \operatorname{rankFactor}(N) + d \cdot 2^{N - 1} \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_mod_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N >= 1 with N = 0 mod 4, and let d be admissible, that is, at most the distance from windowModulus(N) = N to every power of two. Every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + d 2^(N - 1).

The reading is mixture_c for a fair law c. Its flip values are values of the reading and hence nonnegative. By the page on the feature rank the dimension is at least the rank of c, and the theorem on the rank for N = 0 mod 4 applies. This theorem and the next two are the strongest bounds on this page for the dimension of a feature map, each with the factor of its residue class.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. The zero reading of N = 0 cells is a marginal reading with a feature map of dimension 0. For N = 4 the page on simplex-type codes gives a nonnegative marginal reading with a feature map of dimension 145, the rank bound, so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 6} and on {7, ..., 12} is a marginal reading of twelve cells with a feature map of dimension 8192 and takes the value -1, while the theorem gives 126977 for d = 4. The constant kernel 1 on twelve cells is nonnegative and has a feature map of dimension 1, but it is not a marginal reading. The condition N = 0 mod 4 has the same role as for the rank.

**Theorem 1.6 (The linear gap for the dimension of a feature map, odd N).**

$$\forall N \in \mathbb{N}, N \equiv 1 \pmod{2} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 6 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 7 d \cdot 2^{N - 1} \le 6 r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd N and admissible d, every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + (7/6) d 2^(N - 1). The statement is multiplied by 6. The proof is the one of the previous theorem, with the theorem on the rank for odd N. For nine cells d = 2 is admissible, and the dimension is at least 11863; the page on the gap outside the windows gives 12289.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. For N = 1 the page on simplex-type codes gives a nonnegative marginal reading with a feature map of dimension 5, the rank bound, so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is a marginal reading of nine cells with a feature map of dimension 1280 and takes the value -1. The constant kernel 1 on nine cells is nonnegative and has a feature map of dimension 1, but it is not a marginal reading. The condition that N is odd has the same role as for the rank.

**Theorem 1.7 (The linear gap for the dimension of a feature map, N = 2 mod 4).**

$$\forall N \in \mathbb{N}, N \equiv 2 \pmod{4} \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 72 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 49 d \cdot 2^{N - 1} \le 72 r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_mod_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N = 2 mod 4 and admissible d, every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + (49/72) d 2^(N - 1). The statement is multiplied by 72. The proof is the same, with the theorem on the rank for N = 2 mod 4.

The hypotheses are needed; except where a page is named, these examples are checked by hand and not part of the formal statement. For N = 2 the page on simplex-type codes gives a nonnegative marginal reading with a feature map of dimension 17, the rank bound, so d = 1 fails there. The mixture of the law with weight 1/2 on {1, ..., 5} and on {6, ..., 10} is a marginal reading of ten cells with a feature map of dimension 2048 and takes the value -1, while the theorem gives at least 21178 for d = 2. The constant kernel 1 on ten cells is nonnegative and has a feature map of dimension 1, but it is not a marginal reading. The condition N = 2 mod 4 can be dropped if N >= 1 is assumed; the next theorem is the result.

**Theorem 1.8 (The linear gap for the dimension of a feature map, every N >= 1).**

$$\forall N \in \mathbb{N}, 1 \le N \implies \forall d \in \mathbb{N}, (\forall k \in \mathbb{N}, d \le \lvert \operatorname{windowModulus}(N) - 2^{k} \rvert) \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 72 (1 + 2^{N - 1} \operatorname{rankFactor}(N)) + 49 d \cdot 2^{N - 1} \le 72 r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every N >= 1 and admissible d, every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + (49/72) d 2^(N - 1). This follows from the three previous theorems, since 1 and 7/6 are larger than 49/72; for N = 0 mod 4 and for odd N they are stronger. The formal proof applies the theorem on the rank for every N >= 1 to the law of the reading.

All hypotheses are needed. The examples given for the three previous theorems apply here as well: the zero reading of N = 0 cells, d = 1 for one cell, a reading that takes the value -1, and a constant kernel. They are checked by hand and not part of the formal statement, except for the reading of one cell, which is on the page on simplex-type codes.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_mod_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_mod_zero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_dim_of_odd`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_mod_two`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_mod_zero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingLinearGap.rank_add_mul_le_of_odd`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds](MarginalReadingCostBounds.md)
