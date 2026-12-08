# Bouthat–Tripathi Problem 1

## Abstract

The exact joint distribution of least-period counts and invariant-subset counts for a uniform ordered pair of permutations.

Problem 1 (§5, p. 16) asks for the joint law of the numbers of elements of each least positive period and, in particular, for the law of the number of fixed k-element subsets. The source is Number of orbits of k-subsets of permutations by Ludovick Bouthat and Raghavendra Tripathi (2025), arXiv:2508.07463v1.

For every natural n, including zero, let Sₙ be the symmetric group on Fin n and put N = n!. Draw an ordered pair g = (g₁, g₂) uniformly from the N² actual pairs in Sₙ². Its translation is x ↦ g₁ x g₂ on Sₙ. Write L(g,j) for the number of elements of least positive period j, with L(g,0) = 0, and Fₖ(g) for the number of k-element subsets of Sₙ sent to themselves as sets by this translation. The outcome (A,F) has A = (L(g,j)) for 1 ≤ j ≤ N and F = (Fₖ(g)) for 0 ≤ k ≤ N.

Write Pₙ = Part(n)² for the ordered pairs of full partitions of n, including one-cycles and the empty partition at n = 0. Let p(g) record the two full cycle partitions of g in sample order. The centralizer order z(q) for a partition q is the product of ℓᵐ m! over its distinct part lengths ℓ of multiplicity m. The fiber of p has size (N/z(p₁))(N/z(p₂)), so its rational mass is w(p) = 1/(z(p₁)z(p₂)).

For d > 0, form each powered partition by replacing a part ℓ by gcd(ℓ,d) parts of length ℓ/gcd(ℓ,d). The fixed-point table Bₚ(d) is the centralizer order of the common powered partition if the two powered partitions agree, and zero otherwise. A fixed element of the d-th iterate conjugates the inverse of g₂ᵈ to g₁ᵈ. When there is a solution, the solutions form a left coset of the centralizer of g₂ᵈ.

For j > 0 the signed Möbius transform Hₚ(j) sums μ(j/d) Bₚ(d) over the positive divisors d of j, and Hₚ(0) = 0. For every actual pair g and every natural j, H at p(g) equals L(g,j) as an integer. Write Hₚ⁺(j) for the conversion of Hₚ(j) to a natural number, which takes the maximum with zero. For j > 0 the number of j-cycles is Cₚ(j) = Hₚ⁺(j)/j in natural arithmetic, and Cₚ(j) = 0 for j > N. Let h(p) have entries Hₚ⁺(j) for 1 ≤ j ≤ N. An invariant subset chooses whole cycles, so for every natural k the predicted count fₖ(p) is the coefficient of uᵏ in the product over 1 ≤ j ≤ N of (1 + uʲ) raised to Cₚ(j). Write f(p) for the vector of these coefficients at 0 ≤ k ≤ N and J(p) = (h(p), f(p)).

**Theorem 1.1 (Joint law, marginals, and exact counts).**

$$\mathbb{P}\left(E\left(A, F\right)\right) = \sum_{p \in P_{n} \mid E\left(\operatorname{h}\left(p\right), \operatorname{f}\left(p\right)\right)}\,\operatorname{w}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result` (`✓ std3`). ∎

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

- Truth anchor: `D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw.result`
- Dependency: [D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics](../../../S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.md)
- Dependency: [D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower](../../FiniteGroups/PowerMaps/CyclePartitionPower.md)
