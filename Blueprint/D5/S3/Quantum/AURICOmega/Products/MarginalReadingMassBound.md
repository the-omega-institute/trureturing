# The windows as powers of two, and a bound on the weight of few sets

## Abstract

The windows 2^k - 3 <= N <= 2^k with k >= 2 are the N for which one number computed from N is a power of two. For weights with nonnegative flip values the mean over a family closed under symmetric difference does not increase when the family grows. If the weights are nonnegative too, a family of nonempty sets with fewer than 2^(p + 1) - 1 members has weight at most (2^p - 1) c(empty set) plus a multiple of the weight of the other nonempty sets.

**Definition 1.1 (The number that decides the windows).**

$$\operatorname{windowModulus}(N) = \begin{cases}N & N \equiv 0 \pmod{4},\\(N + 3)/2 & N \equiv 1 \pmod{4},\\(N + 2)/2 & N \equiv 2 \pmod{4},\\N + 1 & \text{otherwise}\end{cases},\quad N \in \mathbb{N}$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.windowModulus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a natural number N this natural number is N, (N + 3)/2, (N + 2)/2 or N + 1 when N leaves remainder 0, 1, 2 or 3 on division by 4. Both divisions by 2 are exact. For N = 0, ..., 12 the values are 0, 2, 2, 4, 4, 4, 4, 8, 8, 6, 6, 12 and 12.

**Theorem 1.2 (The windows are the numbers with a power of two).**

$$\forall N \in \mathbb{N}, (\exists k \in \mathbb{N}, \operatorname{windowModulus}(N) = 2^{k}) \iff\ (\exists k \in \mathbb{N}, 2 \le k \land 2^{k} \le N + 3 \land N \le 2^{k})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.windowModulus_eq_two_pow_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A window is the set of the four numbers N with 2^k - 3 <= N <= 2^k, for some k >= 2. By the page on simplex-type codes the windows contain exactly the N >= 1 for which the rank bound 1 + 2^(N - 1) rankFactor(N) is attained. The theorem says that N lies in a window exactly when windowModulus(N) is a power of two. The powers of two include 2^0 = 1. No hypothesis on N is needed: for N = 0 the number is 0 and N lies in no window.

For k >= 2 the number 2^k is divisible by 4, so the window of k contains one number of each residue. These are N = 2^k and N = 2^k - 1, where the number is 2^k, and N = 2^k - 2 and N = 2^k - 3, where it is 2^(k - 1). Conversely, if the number is 2^j, solving for N in each residue class gives N = 2^j, 2^(j + 1) - 3, 2^(j + 1) - 2 or 2^j - 1, and the residue of N forces the exponent of the window to be at least 2.

**Theorem 1.3 (Means do not increase when a closed family grows).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall K \subseteq 2^{\operatorname{Fin} N}, \forall L \subseteq 2^{\operatorname{Fin} N}, (\forall S \in K, \forall T \in K, (S \setminus T) \cup (T \setminus S) \in K) \land (\forall S \in L, \forall T \in L, (S \setminus T) \cup (T \setminus S) \in L) \land K \subseteq L \implies\ \lvert K \rvert \sum_{S \in L} c(S) \le \lvert L \rvert \sum_{S \in K} c(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.card_mul_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mihail N. Kolountzakis; Szilárd Gy. Révész (2006). *Turán's extremal problem for positive definite functions on groups*. DOI: [10.1112/S0024610706023234](https://doi.org/10.1112/S0024610706023234). URL: <https://arxiv.org/abs/math/0312218v1>.

*Commentary.*

Let c be real weights on the sets of N cells whose flip values mixture_c(1, signFlip(A)), the sums over S of c(S) (-1)^|S cap A|, are all nonnegative. Let K be contained in L, both closed under symmetric difference. Then |K| times the weight of L is at most |L| times the weight of K. For K nonempty this says that the mean of c over L is at most its mean over K; for K empty both sides are zero. The weights may be negative and their total is not restricted. For K = {empty set} and L = {empty set, S} the inequality is c(S) <= c(empty set), the first bound of the page on the weight bounds.

By inversion 2^N c(S) is the sum over A of (-1)^|S cap A| times the flip value at A. Summed over the members S of K, the signs give |K| when every member of K meets A in an even number of cells and 0 otherwise, by the signed sum on the page on code laws. So 2^N times the weight of K is |K| times the sum of the flip values at these A. This is Poisson summation for the group of the sets of cells under symmetric difference. A set A that is counted for L is also counted for K, and the flip values are nonnegative.

For nonempty K this is a known fact. Weights with nonnegative flip values are the real positive definite functions on the group of the sets of cells. Kolountzakis and Revesz show that the sums of a positive definite function over the cosets of a subgroup form a positive definite function on the quotient group. Its largest value is the value at the coset K, which is the weight of K. Adding this up over the |L|/|K| cosets of K in L gives the inequality. When c vanishes on K outside the empty set and L is the family of all sets, it is their packing bound for the subgroup K: the total weight is at most (2^N / |K|) c(empty set).

Every hypothesis is needed; these examples are checked by hand and not part of the formal statement. Flip values: on one cell the weights 0 on the empty set and 1 on {0} have flip value -1 at {0}, and the mean is 0 over {empty set} but 1/2 over both sets. Closure of K: on one cell the weights 1 on the empty set and 0 on {0} have flip values 1, and the mean is 0 over K = {{0}} but 1/2 over both sets. For the last two examples take two cells and weight 1 on the empty set and on {1}, weight 0 on {0} and {0, 1}; the flip values are 2, 2, 0, 0. The closed family K = {empty set, {0}} has mean 1/2. The family {empty set, {0}, {1}} contains K, is not closed and has mean 2/3. The family {empty set, {1}} is closed, does not contain K and has mean 1.

**Theorem 1.4 (The weight of few nonempty sets).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall B \subseteq 2^{\operatorname{Fin} N}, \forall p \in \mathbb{N},\ \neg (\emptyset \in B) \land \lvert B \rvert + 1 < 2 \cdot 2^{p} \implies\ \sum_{S \in B} c(S) \le (2^{p} - 1) c(\emptyset) + \frac{2^{p}}{2 \cdot 2^{p} - 1 - \lvert B \rvert} \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S), S \neq \emptyset, \neg (S \in B)} c(S)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.sum_le_of_card_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mihail N. Kolountzakis; Szilárd Gy. Révész (2006). *Turán's extremal problem for positive definite functions on groups*. DOI: [10.1112/S0024610706023234](https://doi.org/10.1112/S0024610706023234). URL: <https://arxiv.org/abs/math/0312218v1>.

*Commentary.*

Let c be nonnegative weights on the sets of N cells with nonnegative flip values. Let B be a family of nonempty sets and p a natural number with |B| + 1 < 2 * 2^p. Write W for the total weight of the other nonempty sets of positive weight. Then the weight of B is at most (2^p - 1) c(empty set) + 2^p W / (2 * 2^p - 1 - |B|). The members of B may have weight zero, and the total weight need not be one. Since no set is heavier than the empty set, |B| c(empty set) is always a bound; the theorem improves it when |B| is at least 2^p and W is small.

The proof finds a family closed under symmetric difference that contains the empty set, contains no member of B and has little weight. Start with K = {empty set}. Let K have these properties and (|B| + 1) |K| < 2^N. A set T outside K such that no symmetric difference of T with a member of K lies in B gives a family with the same properties and twice as many members: K together with these symmetric differences. There are at least 2^N - (|B| + 1) |K| such T. The added weight, summed over all of them, is at most |K| W, because for each member of K the new sets are distinct, nonempty and outside B. So some T adds at most |K| W / (2^N - (|B| + 1) |K|).

For N > p the doubling reaches 2^(N - p - 1) members with weight at most c(empty set) + W/2^p. One more doubling adds at most W/(2 * 2^p - 1 - |B|) and gives 2^(N - p) members. By the theorem on means the total weight of all 2^N sets is at most 2^p times the weight of this family. Subtracting c(empty set) and W gives the claim. For N <= p the total weight is at most 2^N c(empty set), which suffices.

The first term cannot be lowered for any p. This and the other examples are checked by hand and not part of the formal statement. For N = p cells, weight 1 on every set and B the family of all nonempty sets, there are no other sets and both sides are 2^p - 1. For N = p + 1 and the same choice of c and B, |B| + 1 equals 2 * 2^p, W is 0, and the weight 2 * 2^p - 1 of B exceeds 2^p - 1, so the condition on |B| cannot be relaxed to allow equality.

Nonnegative flip values are needed: on one cell the weights 0 on the empty set and 1 on {0} violate the bound for B = {{0}} and p = 1. The empty set has to stay out of B: on one cell with weight 1 on both sets, B = {empty set, {0}} has weight 2 while the bound for p = 1 is 1. Nonnegative weights are used in the averaging step. Whether the bound also holds for weights of both signs is not settled here.

The case W = 0, where the other nonempty sets carry no weight, follows from known results. The total weight is then c(empty set) plus the weight of B, and the claim is that it is at most 2^p c(empty set). Let K be closed under symmetric difference with 2^(N - p) members, among them the empty set and no member of B. Then c vanishes on K outside the empty set, and the packing bound of Kolountzakis and Revesz for the subgroup K gives this claim. The counting argument above supplies such a K for N > p; for N <= p the bound c(S) <= c(empty set) suffices.

For W > 0 the packing bound does not apply to K, since c may be positive on K outside the empty set. The proof uses the inequality of means instead and chooses K by averaging so that this weight is small. A bound with the term in W was not found in the literature searched; the search was limited.

**Theorem 1.5 (The same bound relative to the empty set).**

$$\forall N \in \mathbb{N}, \forall c:2^{\operatorname{Fin} N} \to \mathbb{R},\ (\forall S \subseteq \operatorname{Fin} N, 0 \le c(S)) \land (\forall A \subseteq \operatorname{Fin} N, 0 \le \operatorname{mixture}_{c}(1,\operatorname{signFlip}(A))) \implies\ \forall B \subseteq 2^{\operatorname{Fin} N}, \forall p \in \mathbb{N},\ \neg (\emptyset \in B) \land \lvert B \rvert + 1 < 2 \cdot 2^{p} \implies\ \sum_{S \in B} \frac{c(S)}{c(\emptyset)} \le 2^{p} - 1 + \frac{2^{p}}{2 \cdot 2^{p} - 1 - \lvert B \rvert} \sum_{S \subseteq \operatorname{Fin} N, 0 < c(S), S \neq \emptyset, \neg (S \in B)} \frac{c(S)}{c(\emptyset)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.sum_div_le_of_card_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the hypotheses of the previous theorem the same bound holds for the relative weights c(S)/c(empty set). If c(empty set) is positive, this is the previous bound divided by c(empty set). If c(empty set) is zero, all relative weights are zero by the convention for division by zero, and the right side is 2^p - 1, which is nonnegative. The page on cost bounds applies the bound to the sets of positive weight with at least N/2 cells.

The conditions on B, on |B| and on the flip values are needed; the examples are checked by hand and not part of the formal statement. With weight 1 on every set the relative weights equal the weights. So the two examples above, B = {empty set, {0}} for one cell and p = 1, and B the family of all nonempty sets for N = p + 1 cells, violate the relative bound as well. For the flip values take one cell with weight 1 on the empty set and 2 on {0}. The flip value at {0} is -1. For B = {{0}} and p = 1 the left side is 2 and the right side is 1. Whether the bound also holds for weights of both signs is not settled here.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.card_mul_sum_le`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.sum_div_le_of_card_lt`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.sum_le_of_card_lt`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.windowModulus`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound.windowModulus_eq_two_pow_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws](MarginalReadingCodeLaws.md)
