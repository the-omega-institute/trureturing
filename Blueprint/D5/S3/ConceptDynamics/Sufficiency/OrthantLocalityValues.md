# Orthant Locality Radius: Exact Values and When Pairs Suffice

## Abstract

Robust covering codes give the exact orthant locality radius in nine dimensions, and pairs of holes suffice only for odd width or dimension 2, 3 or 5.

Here r(n,d) is the least locality radius of OrthantLocality, P(n,d) = ⌈(d+2)(n−1)/2⌉ + 1 is the pair bound, and δ_n(d) is the sign game of OrthantLocalityBounds: the max over A in {−1,1}^{d×d} of the min over odd integer vectors s with |s_k| ≤ n−1 of max_i (A s)_i. For even n the bounds of OrthantLocalityBounds bracket 2r(n,d) between (d+2)(n−1) + 2 + δ_n(d) and (d+2)(n−1) + 2 + max(δ_2(d), d−2n), and 2r(2,d) = d + 4 + ε(d), where ε(d) is the punctured sign game defined there.

**Theorem 1.1 (Bounds on the sign game in every dimension).**

$$\begin{aligned}\forall n, d \in \mathbb{N}, n \ge 2 \land d \ge 1 \Rightarrow\\(\forall j \in \mathbb{N}, 2^{j} \le d \land j \equiv d \pmod{2} \Rightarrow j \le \delta_{n}(d)) \land\\(d \operatorname{odd} \land d \ge 7 \Rightarrow \delta_{n}(d) \ge 3) \land (d \operatorname{even} \land d \ge 12 \Rightarrow \delta_{n}(d) \ge 4) \land\\\delta_{n}(d) \le \delta_{2}(d) \land\\(\forall \rho \in \mathbb{N}, d \sum_{i = 0}^{\rho} C\left(d, i\right) < 2^{d} \Rightarrow \delta_{n}(d) \le d - 2\rho - 2)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.delta_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gerzson Kéri (2009). *Tables for bounds on covering codes*. URL: <https://old.sztaki.hu/~keri/codes/2_tables.pdf>.

*Commentary.*

Here C(d,i) is the binomial coefficient, and the sum of C(d,i) over i ≤ ρ is the volume V(d,ρ) of a Hamming ball of radius ρ, the number of words of length d and weight at most ρ.

The lower bounds come from robust codes. Let M be a sign matrix with L columns and at most d rows such that max_i (M x)_i ≥ k for every odd integer vector x in ℤ^L, and let L ≤ d with L ≡ d (mod 2). Splitting the d coordinates into L groups of odd size, and repeating rows, gives δ_n(d) ≥ k for every n ≥ 2, because a sum of an odd number of odd integers is odd. Taking for M all 2^j sign vectors of length j gives max_i (M x)_i = Σ_m |x_m| ≥ j; for j = 0 the two constant rows (1, …, 1) and (−1, …, −1) suffice. A covering code of length 5 with 7 words and radius 1 gives k = 3, and a covering code of length 6 with 12 words and radius 1 gives k = 4; in both cases a finite case check shows that the code stays robust on all odd integer vectors, not only on {−1,1}^L. The covering property of these two codes is classical: 7 and 12 are the least sizes K(5,1) and K(6,1) of such codes.

For the upper bounds, every sign vector is an odd integer vector with |s_k| ≤ n−1, so the min over the larger set is at most the min over {−1,1}^d, which gives δ_n(d) ≤ δ_2(d). The last bound is the classical sphere-covering bound: if d·V(d,ρ) < 2^d, the d balls of radius ρ around the rows miss some sign vector; it differs from every row in more than ρ coordinates, so every row sum is at most d − 2ρ − 2.

**Theorem 1.2 (Values of the sign game).**

$$\begin{aligned}\forall n \in \mathbb{N}, n \ge 2 \Rightarrow\\(\delta_{n}(2), \delta_{n}(3), \delta_{n}(4), \delta_{n}(5), \delta_{n}(6), \delta_{n}(7), \delta_{n}(8), \delta_{n}(9), \delta_{n}(12)) = (0, 1, 2, 1, 2, 3, 2, 3, 4)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.delta_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The values do not depend on n. In particular δ_n(d) = δ_2(d) for these d and every n ≥ 2, which is exactly what makes the bounds of OrthantLocalityBounds meet for even n. For d ≠ 8 the lower and upper bounds of the previous theorem coincide, with radii ρ = 0, 0, 0, 1, 1, 1, 2, 3 for d = 2, 3, 4, 5, 6, 7, 9, 12. At d = 8 the count gives only δ_2(8) ≤ 4, and EightWordPuncturedCover supplies δ_2(8) ≤ 2 and ε(8) ≤ 2. That kernel-checked search is needed only for the value at d = 8 here and in the next theorem. The bounds of the previous theorem, the classification of the dimensions in which pairs suffice and the excess theorem do not use it.

**Theorem 1.3 (Exact radii for every even width).**

$$\begin{aligned}\forall n \in \mathbb{N}, n \operatorname{even} \land n \ge 2 \Rightarrow\\r\left(n, 2\right) = 2n - 1, 2r\left(n, 3\right) = 5n - 2, r\left(n, 4\right) = 3n - 1,\\2r\left(n, 5\right) = 7n - 4, r\left(n, 6\right) = 4n - 2, 2r\left(n, 7\right) = 9n - 4,\\r\left(n, 8\right) = 5n - 3, 2r\left(n, 9\right) = 11n - 6, r\left(n, 12\right) = 7n - 4\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_even_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even n ≥ 4 the term d − 2n is at most δ_2(d) in all nine dimensions, and the two bounds meet at (d+2)(n−1) + 2 + δ_n(d). For n = 2 and d ≤ 7 the same holds; for n = 2 and d = 8, 9, 12 the exact formula of width two with ε(8) = 2, ε(9) = 3, ε(12) = 4 gives r(2,8) = 7, r(2,9) = 8 and r(2,12) = 10, which fit the same rows. For d = 3 the row 2r(n,3) = 5n − 2 agrees with the radius 2n − 1 + ⌊n/2⌋ of WideOctantLocality.

**Theorem 1.4 (Pairs of holes give the radius exactly when n is odd or d is 2, 3 or 5).**

$$\forall n, d \in \mathbb{N}, n \ge 1 \land d \ge 2 \Rightarrow (r\left(n, d\right) = P\left(n, d\right) \Leftrightarrow n \operatorname{odd} \lor d \in \{2, 3, 5\})$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_eq_pairBound_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For even n, 2P(n,d) equals (d+2)(n−1) + 2 + (d mod 2). The values δ_2(2) = 0, δ_2(3) = 1 and δ_2(5) = 1 equal d mod 2, and the upper bound then gives r(n,d) ≤ P(n,d). For even d ≥ 4 the four sign vectors of length 2 give δ_n(d) ≥ 2, and for odd d ≥ 7 the length-5 code gives δ_n(d) ≥ 3, so the radius exceeds the pair bound. For even n, dimension 5 is therefore the last dimension in which pairs of holes determine the radius.

**Theorem 1.5 (The excess over the pair bound is unbounded).**

$$\begin{aligned}\forall n, d \in \mathbb{N}, n \operatorname{even} \land n \ge 2 \Rightarrow\\(\forall j \in \mathbb{N}, 2^{j} \le d \land j \equiv d \pmod{2} \Rightarrow j - (d \operatorname{mod} 2) \le 2(r\left(n, d\right) - P\left(n, d\right))) \land\\(\forall B \in \mathbb{N}, 2 \cdot 4^{B} \le d \Rightarrow P\left(n, d\right) + B \le r\left(n, d\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_sub_pairBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine δ_n(d) ≥ j from the sign vectors of length j with the lower bound (d+2)(n−1) + 2 + δ_n(d) ≤ 2r(n,d) and the formula for 2P(n,d). For the second line, choose j = 2B when d is even and j = 2B + 1 when d is odd. For even d the first line gives the same conclusion already for 4^B ≤ d.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.delta_bounds`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.delta_values`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_eq_pairBound_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_even_values`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues.localityRadius_sub_pairBound`
- Dependency: [D5/S3/Combinatorics/Hamming/EightWordPuncturedCover](../../Combinatorics/Hamming/EightWordPuncturedCover.md)
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds](OrthantLocalityBounds.md)
