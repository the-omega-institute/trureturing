# A gap above the rank bound for N = 3 * 2^p - 3 cells

## Abstract

For N = 3 * 2^p - 3 cells with p >= 2, a fair law with nonnegative flip values has rank at least 1 + 2^(N - 1) rankFactor(N) + 2^p 2^(N - 1), and every feature map of a nonnegative marginal reading has at least this dimension.

**Theorem 1.1 (For N = 3 * 2^p - 3 the rank exceeds the bound by at least 2^p 2^(N - 1)).**

$$\forall N, p \in \mathbb{N}, 2 \le p \land N = 3 \cdot 2^{p} - 3 \implies\ \forall c:2^{\operatorname{Fin} N} \to \mathbb{R}, \operatorname{IsFairLaw}(c) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 2^{p} \cdot 2^{N - 1} \le \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S)} 4^{\lvert S \rvert}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound.rank_add_two_pow_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p >= 2 and N = 3 * 2^p - 3, so N = 9, 21, 45, 93 and so on. The rank of a fair law c is the sum of 4^|S| over the sets S of positive weight. For every fair law on N cells with nonnegative flip values it is at least the bound 1 + 2^(N - 1) rankFactor(N) of the page on the rank bound plus 2^p 2^(N - 1). Here rankFactor(N) = 5 N - 1, because N leaves remainder 1 on division by 4. The theorem is a lower bound; it does not say whether some law attains it.

For N = 9 the value is 12289, the same as on the page on the gap outside the windows. For larger p it is larger: the added term there is 4 * 2^(N - 1) for these N, and here it is 2^p times 2^(N - 1). For N = 21 the value is 117440513. Checked by hand and not part of the formal statement, the value equals 1 + (2^p - 1) 4^(3 * 2^(p - 1)).

For the proof write P = 2^p. The excess of c is the difference between the rank and the rank bound, divided by 2^(N - 1). By the page on cost bounds the claim is equivalent to the excess being at least P. Call a set of positive weight large if it has at least N/2 cells, and small if it is nonempty and has fewer. Let m be the number of large sets, and let X and W be the weights of the large and of the small sets divided by c(empty set).

The page on cost bounds gives, for this N, the count bound 4 (m + 1 - 3 P/2) and the weight bound 2 (3 P/2 - 1 - X) + 7 W for the excess from below. Both hold for a fair law in which no set is heavier than the empty set; the count bound also needs a nonnegative flip value at the set of all cells. Nonnegative flip values give both conditions. Since no set is heavier than the empty set, X <= m.

If m + 1 <= P, the weight bound with X <= m gives at least P. If m + 1 >= 7 P/4, the count bound gives at least P. In between put a = m + 1 - P. The mass bound for few sets gives X <= P - 1 + W P/(P - a). If P/(P - a) <= 7/2, inserting this in the weight bound again gives at least P.

Otherwise a > 5 P/7. For 0 <= t <= 1/5 the general certificate of the page on cost bounds, with coefficients that mix the count and the weight, shows that the excess is at least 4 m + (3 + t) N - (3 - t) - 2 t X + (1 + 2 t) W - rankFactor(N). It uses the same conditions as the count bound. For t = (P - a)/(2 a), which is less than 1/5, the mass bound on X makes the terms with W cancel and leaves 4 a - 2 P + t P. This is at least P for a > 5 P/7. Beyond the conditions of the count bound, only the mass bound uses the flip values.

The hypotheses are needed; except where a page is named, the examples are checked by hand and not part of the formal statement. For p = 1 the formula gives N = 3, which lies in a window; by the page on simplex-type codes some law on three cells has rank 49, the value of the rank bound without the added term. For p = 0 it gives N = 0, where weight 1 on the empty set has rank 1 while the claimed bound would be 2. The equation for N cannot be dropped: for N = 8 the rank bound 4865 is attained, again by the page on simplex-type codes. For N = 9 the law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is fair and has rank 4^5 + 4^4 = 1280, but its flip value at {1, 6} is -1. The weight 1 on the empty set has all flip values 1 and rank 1, but it is not fair for N >= 1.

**Theorem 1.2 (The same gap for the dimension of a feature map).**

$$\forall N, p \in \mathbb{N}, 2 \le p \land N = 3 \cdot 2^{p} - 3 \implies\ \forall \kappa:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to (\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R},\ \operatorname{IsMarginalReading}(\kappa) \land (\forall x, y, 0 \le \kappa(x,y)) \implies\ \forall r \in \mathbb{N}, \forall \varphi:(\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})) \to \mathbb{R}^{r},\ (\forall x, y, \kappa(x,y) = \langle \varphi(x), \varphi(y) \rangle) \implies 1 + 2^{N - 1} \operatorname{rankFactor}(N) + 2^{p} \cdot 2^{N - 1} \le r$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound.rank_add_two_pow_le_dim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same N and p, every feature map of a nonnegative marginal reading of N unit-quaternion cells into a real Euclidean space has dimension at least 1 + 2^(N - 1) rankFactor(N) + 2^p 2^(N - 1). The reading is mixture_c for a fair law c, its flip values are values of the reading and hence nonnegative, and the dimension is at least the rank of c by the page on the feature rank. The previous theorem bounds this rank.

The conditions on p and N are needed: for three and for eight cells the page on simplex-type codes gives a nonnegative marginal reading with a feature map of dimension 1 + 2^(N - 1) rankFactor(N). The other hypotheses are needed as well; checked by hand and not part of the formal statement, the zero function has a feature map of dimension 0 and is not a marginal reading of nine cells, and the mixture of the law with weight 1/2 on {1, ..., 5} and on {6, ..., 9} is a marginal reading of nine cells with a feature map of dimension 1280 that takes the value -1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound.rank_add_two_pow_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingTripleBound.rank_add_two_pow_le_dim`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds](MarginalReadingCostBounds.md)
