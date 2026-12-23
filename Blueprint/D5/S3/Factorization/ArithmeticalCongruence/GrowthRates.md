# Three Factorization Growth Rates in Singular Arithmetical Congruence Monoids

## Abstract

The number of prime divisors determines maximum support growth, and singular local and global monoids have different minimum-length rates.

Question 3.8 in Chapman, Dugan, Gaskari, Lycan, Mendoza De La Cruz, O’Neill, and Ponomarenko, arXiv:2411.17010v1, printed p. 11, asks for the growth of maximum support, minimum ordinary length, and minimum largest multiplicity along the positive integer powers of a fixed nonunit in a singular arithmetical congruence monoid. The citation uses the preprint’s wording and numbering.

**Definition 1.1 (Factorizations in the original monoid).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.IsFactorization`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.IsFactorization` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A factorization of y is a finite multiset of atoms of M(a,b) whose product is y. An atom is a natural u > 1 congruent to a modulo b that admits no splitting into two such nonunits. Group equal multiset entries by their counts to obtain the paper’s factorization coordinates. Conversely, expand each positive coordinate into that many copies of its atom. The ordering of the distinct atoms has no effect on the three lengths.

**Definition 1.2 (Support length).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.supportLength`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.supportLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the distinct atoms in the multiset. This is the paper’s 0-length, which counts coordinates of positive multiplicity.

**Definition 1.3 (Ordinary length).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.ordinaryLength`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.ordinaryLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count all the entries of the multiset with multiplicity. This is the paper’s 1-length.

**Definition 1.4 (Largest multiplicity).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxMultiplicity`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the maximum number of copies of any atom in the multiset. This is the paper’s ∞-length.

**Definition 1.5 (Maximum support over factorizations).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxSupport`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxSupport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write L₀(y) for the maximum support length among all factorizations of y.

**Definition 1.6 (Minimum ordinary length over factorizations).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minLength`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write m₁(y) for the minimum ordinary length among all factorizations of y.

**Definition 1.7 (Minimum largest multiplicity over factorizations).**

Lean statement: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minMaxMultiplicity`

*Formalization.* `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minMaxMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write m∞(y) for the minimum largest multiplicity among all factorizations of y. All three extrema are attained for every nonunit. Induction on y gives an atomic factorization by splitting each reducible nonunit into smaller nonunits. The total prime multiplicity of y bounds the length of each factorization and hence its support and largest multiplicity. The extrema can be attained by different factorizations.

**Theorem 1.8 (The three growth rates with their full bounds).**

$$\begin{aligned}n^{r-1} \le C_{1}K_{n}^{r} \land K_{n}^{r} \le C_{2}n^{r-1}\quad n \ge N\\n \le Cm_{\infty}(x^{n}) \land m_{\infty}(x^{n}) \le m_{1}(x^{n}) \land m_{1}(x^{n}) \le En\quad q=1, n>0\\1 \le m_{\infty}(y) \le m_{1}(y) \le C\quad q \ge 2\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.three_growth_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Spencer Chapman, Eli B. Dugan, Shadi Gaskari, Emi Lycan, Sarah Mendoza De La Cruz, Christopher O’Neill, and Vadim Ponomarenko (2024). *Some asymptotic results on p-lengths of factorizations for numerical semigroups and arithmetical congruence monoids*. DOI: [10.48550/arXiv.2411.17010](https://doi.org/10.48550/arXiv.2411.17010). URL: <https://arxiv.org/abs/2411.17010v1>.

*Commentary.*

Fix positive a and b with a² ≡ a (mod b), d = gcd(a,b) > 1, and a nonunit x in M(a,b). Let r count the distinct primes of x and q the distinct primes of d. In the first row, Kₙ = L₀(xⁿ). Positive natural constants C₁, C₂ and N work simultaneously for every natural n ≥ N. Taking positive real r-th roots gives lower and upper amplitudes C₁ to the power −1/r and C₂ to the power 1/r multiplying n to the power (r − 1)/r. Thus the maximum support is Θ(n^((r − 1)/r)), including Θ(1) for r = 1.

If q = 1, positive natural constants C and E work for every positive integer n. The exact inequalities are n ≤ C m∞(xⁿ), m∞(xⁿ) ≤ m₁(xⁿ), and m₁(xⁿ) ≤ En. Both minima therefore have order Θ(n) with lower amplitude 1/C and upper amplitude E.

If q ≥ 2, a single positive natural C depending only on the monoid works for every nonunit y. The exact inequalities are 1 ≤ m∞(y) ≤ m₁(y) ≤ C. Every positive power of x is a nonunit, so both minima have order Θ(1) along those powers. The conditions d > 1 and d dividing x give 1 ≤ q ≤ r, and the complementary modulus b/d may be 1.

For the support lower bound, factor the nonunit cofactor of a whole grid and include every grid atom in the resulting factorization. For the upper bound, choose a factorization attaining maximum support. The coordinate estimate counts its distinct atoms below the cutoff T, and each distinct heavier atom uses more than T of the shared prime multiplicity budget nΩ(x), where Ω counts rational prime factors with multiplicity. Choosing T at the scale n to the power 1/r gives the two support inequalities.

When d has a single prime divisor p, atom_bounded_coordinate bounds vₚ(u) for every atom u by B = (φ(b/d) + 1)vₚ(d). Since vₚ(xⁿ) = nvₚ(x) ≥ n, each factorization has at least n/B atom occurrences. At the fixed cutoff H = 2BΩ(x), the total prime budget nΩ(x) allows at most n/(2B) occurrences with Ω(u) > H. By card_supported_atoms_le, the others fall in at most F = B(H + 1)^(r − 1) distinct types. In a factorization attaining the minimum largest multiplicity, some atom therefore occurs at least n/(2BF) times. Every atom consumes at least one unit of the required valuation, giving the upper bound on ordinary length. The proof takes C = 2BF and E = vₚ(x).

For global monoids, an atom supported on the primes of d can absorb full periods of one required prime while staying an atom. If the seed atom fits with a reserve of d, absorb as many periods as possible and factor the remaining cofactor, whose valuation at the selected prime is bounded. If the seed with the reserve fails to divide y, a deficient required valuation already bounds the length. The two cases give a bound uniform in y. For seed u, shifted prime p and L = φ(b/d), the proof uses C = du + vₚ(d) + L + 1.

Banister, Chaika, Chapman, and Meyerson (2007), Theorem 2.4(1) and its proof, give the local valuation bound k ≤ vₚ(u) ≤ k + t − 1 for each atom u, where d = pᵏ and t is the least positive exponent with pᵗ in the monoid. Summing those valuations gives linear minimum ordinary length. Their Theorem 2.3 and Baginski, Chapman, and Schaeffer (2008), Theorem 4.2, give a uniform bound on the shortest global factorization. The latter proof uses the amenable atom construction. That uniform bound yields constant order for both global minima.

In the question’s own paper, Example 3.3 gives bounded minima in M(6,6), Theorem 3.5 gives linear minima on the specified support in M(4,6), and Propositions 3.6 and 3.7 give support exponents 1/2 for 28 and 40 and 2/3 for 70 in M(4,6). The general support exponent and the local bound on minimum largest multiplicity extend those checked results. The conclusion answers the question at the growth-order scale of §3. Priority beyond the cited sources and the wording of the version of record remain unverified.

## References

- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.IsFactorization`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxMultiplicity`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.maxSupport`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minLength`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.minMaxMultiplicity`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.ordinaryLength`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.supportLength`
- Truth anchor: `D5/S3/Factorization/ArithmeticalCongruence/GrowthRates.three_growth_rates`
- Dependency: [D5/S3/Factorization/ArithmeticalCongruence/Coordinates](Coordinates.md)
