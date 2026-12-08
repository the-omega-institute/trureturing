# Bouthat–Tripathi Problem 1

## Abstract

The exact joint distribution of least-period counts and invariant-subset counts for a uniform ordered pair of permutations.

Problem 1 (§5, p. 16) asks for the joint law of the numbers of elements of each least positive period and, in particular, for the law of the number of fixed k-element subsets. The source is Number of orbits of k-subsets of permutations by Ludovick Bouthat and Raghavendra Tripathi (2025), arXiv:2508.07463v1.

For every natural n, including zero, let Sₙ be the symmetric group on Fin n and put N = n!. Draw an ordered pair g = (g₁, g₂) uniformly from the N² actual pairs in Sₙ². Its translation is x ↦ g₁ x g₂ on Sₙ. Write L(g,j) for the number of elements of least positive period j, with L(g,0) = 0, and Fₖ(g) for the number of k-element subsets of Sₙ sent to themselves as sets by this translation. The outcome (A,F) has A = (L(g,j)) for 1 ≤ j ≤ N and F = (Fₖ(g)) for 0 ≤ k ≤ N.

Write Pₙ = Part(n)² for the ordered pairs of full partitions of n, including one-cycles and the empty partition at n = 0. Let p(g) record the two full cycle partitions of g in sample order. The centralizer order z(q) for a partition q is the product of ℓᵐ m! over its distinct part lengths ℓ of multiplicity m. The fiber of p has size (N/z(p₁))(N/z(p₂)), so its rational mass is w(p) = 1/(z(p₁)z(p₂)).

For d > 0, form each powered partition by replacing a part ℓ by gcd(ℓ,d) parts of length ℓ/gcd(ℓ,d). The fixed-point table Bₚ(d) is the centralizer order of the common powered partition if the two powered partitions agree, and zero otherwise. A fixed element of the d-th iterate conjugates the inverse of g₂ᵈ to g₁ᵈ. When there is a solution, the solutions form a left coset of the centralizer of g₂ᵈ.

For j > 0 the signed Möbius transform Hₚ(j) sums μ(j/d) Bₚ(d) over the positive divisors d of j, and Hₚ(0) = 0. For every actual pair g and every natural j, H at p(g) equals L(g,j) as an integer. Write Hₚ⁺(j) for the conversion of Hₚ(j) to a natural number, which takes the maximum with zero. For j > 0 the number of j-cycles is Cₚ(j) = Hₚ⁺(j)/j in natural arithmetic, and Cₚ(j) = 0 for j > N. Let h(p) have entries Hₚ⁺(j) for 1 ≤ j ≤ N. An invariant subset chooses whole cycles, so for every natural k the predicted count fₖ(p) is the coefficient of uᵏ in the product over 1 ≤ j ≤ N of (1 + uʲ) raised to Cₚ(j). Write f(p) for the vector of these coefficients at 0 ≤ k ≤ N and J(p) = (h(p), f(p)).

**Definition 1.1 (Two-sided translation).**

$$\operatorname{T}\left(a, b\right)\left(x\right) = a\,x\,b$$

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.translation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any group G and elements a and b of G, T(a,b) is the permutation of G given by left multiplication by a followed by right multiplication by b. The display holds for every x in G.

**Theorem 1.2 (Powers of a two-sided translation).**

$$\operatorname{T}\left(a, b\right)^{d} = \operatorname{T}\left(a^{d}, b^{d}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.translation_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any group G, elements a and b of G, and natural d, this is an equality of permutations of G.

**Theorem 1.3 (Fixed points form a left coset).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.fixedPoints_translation_eq_leftCoset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.fixedPoints_translation_eq_leftCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a, b, and x₀ be elements of a group G with T(a,b)(x₀) = x₀. The set of all x in G with T(a,b)(x) = x equals the left coset obtained by multiplying the centralizer of b on the left by x₀.

**Theorem 1.4 (Natural cardinality of the fixed points).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.nat_card_fixedPoints_translation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.nat_card_fixedPoints_translation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any group G and elements a and b, Nat.card of the subtype of x in G with T(a,b)(x) = x equals Nat.card of the subgroup centralizing b if b⁻¹ is conjugate to a, and equals zero otherwise. Nat.card assigns zero to an infinite type.

**Definition 1.5 (Ordered permutation pairs).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PermutationPair`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PermutationPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any natural n, this is the product of Equiv.Perm (Fin n) with itself, with the two permutations in sample order.

**Definition 1.6 (Ordered partition pairs).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PartitionPair`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PartitionPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any natural n, this is the product of Nat.Partition n with itself.

**Definition 1.7 (Full cycle partitions of a pair).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionsOfPair`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionsOfPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any ordered pair g of permutations of Fin n, p(g) applies finPartition to its two components in order. Each component of the output is a partition of n including one-cycles.

**Definition 1.8 (Uniform mass of a pair event).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any predicate on ordered pairs of permutations of Fin n, count the pairs in the universal finset satisfying the predicate and divide the count by (n!)² in ℚ.

**Definition 1.9 (Weight of a full partition).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionWeight`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any partition q of n, its weight is 1 divided by centralizerFactor q after casting the factor to ℚ.

**Definition 1.10 (Weight of an ordered partition pair).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionPairWeight`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionPairWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any ordered pair p of partitions of n, w(p) is the rational product of the two partition weights.

**Theorem 1.11 (Group an event by its partition pairs).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_eq_partitionSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_eq_partitionSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let an event on ordered permutation pairs on Fin n and a predicate on ordered pairs of partitions of n satisfy the following condition for every g. The event holds at g if and only if the predicate holds at p(g). The uniform mass of the event then equals the sum of w(p) over partition pairs p satisfying the predicate.

**Theorem 1.12 (Events of a partition-determined outcome).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairOutcome_eq_partitionSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairOutcome_eq_partitionSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let an outcome map on ordered permutation pairs on Fin n and another map on ordered pairs of partitions of n take values in the same arbitrary type. Suppose that for each g the first outcome at g equals the second at p(g). For every predicate on the outcome type, the uniform mass of the pairs where the first outcome satisfies the predicate equals the sum of w(p) over partition pairs p where the second outcome satisfies it.

**Theorem 1.13 (Total partition-pair weight).**

$$\sum_{p \in P_{n}}\,\operatorname{w}\left(p\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.sum_partitionPairWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the sum ranges over all ordered pairs of partitions of n and is taken in ℚ.

**Definition 1.14 (Fixed-point table from two partition families).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionFixedCount`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionFixedCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given two functions from ℕ to Nat.Partition n and any natural d, compare their values at d. If these agree, return the natural centralizerFactor of the common partition. Otherwise return zero.

**Definition 1.15 (Type of the two observed vectors).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.JointOutcome`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.JointOutcome` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any natural n and N = n!, this is the product of the function types from Fin N to ℕ and from Fin (N + 1) to ℕ, in that order.

**Definition 1.16 (Observed joint statistics).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an ordered pair g of permutations of Fin n, take the translation T(g₁,g₂) on Sₙ. With N = n!, the first vector at i in Fin N is the number of elements of least positive period i.val + 1. The second vector at k in Fin (N + 1) is Nat.card of the subtype of k.val-element subsets of Sₙ that this translation sends to themselves.

**Definition 1.17 (Joint statistics from a supplied power operation).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionJointStatistics`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionJointStatistics` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a map Q taking a partition of n and a natural exponent to a partition of n, and an ordered partition pair p, form the table partitionFixedCount from the two functions Q(p₁,·) and Q(p₂,·). Let H be the signed Möbius transform periodInversion of that table and N = n!. The first vector at i in Fin N is H(i.val + 1).toNat. The second at k in Fin (N + 1) is the coefficient of degree k.val in the product in Polynomial ℕ of (1 + Xʲ) raised to H(j).toNat / j over 1 ≤ j ≤ N. Division is natural division.

**Theorem 1.18 (The supplied power operation recovers both vectors).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics_eq_partitionJointStatistics`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics_eq_partitionJointStatistics` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q map a partition of n and a natural exponent to a partition of n. Suppose that Q(finPartition σ,d) = finPartition (σᵈ) for every permutation σ of Fin n and every positive natural d. For every ordered permutation pair g on Fin n, jointStatistics g equals partitionJointStatistics Q (p(g)) as a pair of vectors.

**Theorem 1.19 (Joint law from a supplied power operation).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_joint_of_powerPartition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_joint_of_powerPartition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Q map a partition of n and a natural exponent to a partition of n and satisfy Q(finPartition σ,d) = finPartition (σᵈ) for every permutation σ of Fin n and every positive natural d. For every predicate E on JointOutcome n, the uniform mass of permutation pairs g with E(jointStatistics g) equals the sum of w(p) over ordered partition pairs p with E(partitionJointStatistics Q p).

**Definition 1.20 (The gcd-powered fixed-point table).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedCount`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p and every natural d, apply gcdPowerPartition at d to both components. Bₚ(d) is the natural centralizerFactor of the common powered partition when the partitions agree, and zero otherwise.

**Definition 1.21 (Signed inversion of the gcd-powered table).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p, Hₚ is the integer-valued periodInversion of Bₚ. For positive j, it sums μ(j/d) times the integer cast of Bₚ(d) over the positive divisors d of j. At j = 0 the divisor sum is empty and Hₚ(0) = 0.

**Definition 1.22 (Cycle count from the signed table).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdCycleCount`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdCycleCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p and every natural j, Cₚ(j) is Hₚ(j).toNat divided by j in ℕ, using the same expression at j = 0.

**Definition 1.23 (The period vector from the signed table).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodVector`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p, the vector h(p) at i in Fin (n!) is Hₚ(i.val + 1).toNat.

**Definition 1.24 (The invariant-subset coefficient).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedSubsetCount`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedSubsetCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p and every natural k, fₖ(p) is the degree-k coefficient of the product in Polynomial ℕ of (1 + Xʲ) raised to Cₚ(j) over 1 ≤ j ≤ n!.

**Definition 1.25 (Joint statistics for a partition pair).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdJointStatistics`

*Formalization.* `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdJointStatistics` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered partition pair p, J(p) has first component h(p) on Fin (n!). The second component sends k in Fin (n! + 1) to gcdFixedSubsetCount p k.val.

**Theorem 1.26 (The signed table gives the actual least-period count).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_eq_periodCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_eq_periodCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every ordered pair g of permutations of Fin n and every natural j, including zero, the entry of the signed table for p(g) at j equals the integer cast of L(g,j).

**Theorem 1.27 (Nonnegativity, divisibility, cutoff, and total).**

Lean statement: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be any ordered pair of partitions of n and N = n!. For every natural j, including zero, Hₚ(j) is nonnegative and divisible in ℤ by the integer cast of j. For every natural j > N, Hₚ(j) = 0. The sum of Hₚ(j) over 1 ≤ j ≤ N equals the integer cast of N.

**Theorem 1.28 (The joint law from the gcd-powered table).**

$$\mathbb{P}\left(E\left(A, F\right)\right) = \sum_{p \in P_{n} \mid E\left(\operatorname{h}\left(p\right), \operatorname{f}\left(p\right)\right)}\,\operatorname{w}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_gcdJoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every predicate E on JointOutcome n, the uniform mass of pairs g with E(jointStatistics g) equals the sum of w(p) over partition pairs p with E(J(p)).

**Theorem 1.29 (Joint law, marginals, and exact counts).**

$$\mathbb{P}\left(E\left(A, F\right)\right) = \sum_{p \in P_{n} \mid E\left(\operatorname{h}\left(p\right), \operatorname{f}\left(p\right)\right)}\,\operatorname{w}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result` (`✓ std3`). ∎

*Resolves.* `Problems/bouthat-tripathi-random-pair-statistics` (proved) by `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bouthat-tripathi-random-pair-statistics","declaration_gid":"D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ludovick Bouthat and Raghavendra Tripathi (2025). *Number of orbits of k-subsets of permutations*. DOI: [10.48550/arXiv.2508.07463](https://doi.org/10.48550/arXiv.2508.07463). URL: <https://arxiv.org/abs/2508.07463v1>.

*Commentary.*

The joint law in the display holds for every predicate E on ordered pairs of vectors of the same shapes as A and F, with natural entries. For every period vector a indexed by 1 ≤ j ≤ N and every subset-count vector t indexed by 0 ≤ k ≤ N, with arbitrary natural entries, the joint point mass is

$$
\mathbb{P}\left({}\left(A, F\right) = {}\left(a, t\right)\right) = \sum_{p \in P_{n} \mid \operatorname{h}\left(p\right) = a \land \operatorname{f}\left(p\right) = t}\,\frac{1}{\operatorname{z}\left(p_{1}\right)\,\operatorname{z}\left(p_{2}\right)}
$$

For every such period vector a, the period-vector marginal is

$$
\mathbb{P}\left(A = a\right) = \sum_{p \in P_{n} \mid \operatorname{h}\left(p\right) = a}\,\operatorname{w}\left(p\right)
$$

For every natural m and every pair of maps ℓ, a from Fin m to the naturals, the period-window marginal is given by the display. The query ℓ can repeat lengths and can include zero and lengths above N. The case m = 0 is included.

$$
\mathbb{P}\left({}\left(\operatorname{L}\left(g, \ell\left(i\right)\right)\right)_{i \in \operatorname{Fin}\left(m\right)} = a\right) = \sum_{p \in P_{n} \mid {}\left(H_{p}^{+}\left(\ell\left(i\right)\right)\right)_{i \in \operatorname{Fin}\left(m\right)} = a}\,\operatorname{w}\left(p\right)
$$

For every natural-valued vector t indexed by 0 ≤ k ≤ N, the subset-vector marginal is

$$
\mathbb{P}\left(F = t\right) = \sum_{p \in P_{n} \mid \operatorname{f}\left(p\right) = t}\,\operatorname{w}\left(p\right)
$$

For every natural k with k ≤ N and every natural t, the fixed-k marginal is

$$
\mathbb{P}\left(\left(F_{k}\right)\left(g\right) = t\right) = \sum_{p \in P_{n} \mid \left(f_{k}\right)\left(p\right) = t}\,\operatorname{w}\left(p\right)
$$

For every actual ordered pair g and every natural j > N, the actual period count L(g,j) is zero.

For every partition pair p in Pₙ and every natural k, including k > N, the coefficient fₖ(p) equals the following partition-binomial sum. Here mⱼ(ρ) is the multiplicity of j in ρ, and binom counts choices of distinct cycles.

$$
\left(f_{k}\right)\left(p\right) = \sum_{\rho \in \operatorname{Part}\left(k\right)}\,\prod_{1 \le j \le k}\,\operatorname{binom}\left(\left(C_{p}\right)\left(j\right), \left(m_{j}\right)\left(\rho\right)\right)
$$

For every actual ordered pair g and every natural k, including k > N, the actual fixed-subset count uses the cycle counts of p(g) in the same sum.

$$
\left(F_{k}\right)\left(g\right) = \sum_{\rho \in \operatorname{Part}\left(k\right)}\,\prod_{1 \le j \le k}\,\operatorname{binom}\left(\left(C_{\operatorname{p}\left(g\right)}\right)\left(j\right), \left(m_{j}\right)\left(\rho\right)\right)
$$

For every partition pair p in Pₙ the endpoint coefficients at k = 0 and k = N both equal one, corresponding to choosing the empty subset and the entire set.

The weights sum to one over all ordered partition pairs. The actual joint point masses sum to one over the image J(Pₙ), where each distinct outcome is counted once.

$$
\sum_{p \in P_{n}}\,\operatorname{w}\left(p\right) = 1,\quad\sum_{y \in \operatorname{J}\left(P_{n}\right)}\,\mathbb{P}\left({}\left(A, F\right) = y\right) = 1
$$

Theorem 2.1 of the cited paper gives the pointwise binomial count. Corollary 2.3 gives the pointwise period formula and averages the fixed-subset count to obtain the orbit count. The joint law here groups the class weights by the full finite outcome.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.JointOutcome`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PartitionPair`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.PermutationPair`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.fixedPoints_translation_eq_leftCoset`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdCycleCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdFixedSubsetCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdJointStatistics`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_eq_periodCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodInversion_spec`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.gcdPeriodVector`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.jointStatistics_eq_partitionJointStatistics`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.nat_card_fixedPoints_translation`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionFixedCount`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionJointStatistics`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionPairWeight`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionWeight`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.partitionsOfPair`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.sum_partitionPairWeight`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.translation`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.translation_pow`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_eq_partitionSum`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_gcdJoint`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairMass_joint_of_powerPartition`
- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.uniformPairOutcome_eq_partitionSum`
- Dependency: [D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics](../../../S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.md)
- Dependency: [D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower](../../FiniteGroups/PowerMaps/CyclePartitionPower.md)
