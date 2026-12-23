# Native clock populations through degree five

## Abstract

Classify the sizes of supported native clock populations matching the first five retention moments.

**Theorem 1.1 (Divisibility from the first five moments).**

$$\forall N \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{Q}\right),\; \left(\operatorname{NativeList}\left(L\right) \land \left(\operatorname{PowerSum}\left(L, 1\right) = \frac{N}{2} \land \left(\operatorname{PowerSum}\left(L, 2\right) = \frac{55N}{192} \land \left(\operatorname{PowerSum}\left(L, 3\right) = \frac{23N}{128} \land \left(\operatorname{PowerSum}\left(L, 4\right) = \frac{2449N}{20480} \land \operatorname{PowerSum}\left(L, 5\right) = \frac{2035N}{24576}\right)\right)\right)\right)\right) \Rightarrow 49545216 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.

Write J(x) = x(x − 1)(x + 1)²(x + 4). The common denominator D of the circle legs is a unit modulo 32. On the normalized circle modulo 32, J vanishes. Thus J(x)/32 has denominator coprime to 2 and 3, and its raw sum is −18125N/262144. This forces 2¹⁸ to divide N.

Write G(x) = x(x² − 1)(x² − 4). For a reduced aperture p/q, the denominator p² + q² is a unit modulo 7, since the only sum of two squares vanishing modulo 7 has both legs zero. The normalized circle has clock coordinate in {0, ±1, ±2}, so G(x)/7 has denominator coprime to 7. The sum of G is 29107N/24576, which forces 7 to divide N. All five raw target moments have denominators coprime to 7.

The fourth-moment count also forces 3³ to divide N. Together these prime-power conditions give 49545216 = 2¹⁸ · 3³ · 7.

**Theorem 1.2 (The admissible population sizes).**

$$\forall N \in \mathbb{N},\; \operatorname{QuinticPopulation}\left(N\right) \Leftrightarrow 49545216 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_population_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

QuinticPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7, the interior of the interval with endpoints (4 ± √7)/8. The first five raw power sums are N/2, 55N/192, 23N/128, 2449N/20480 and 2035N/24576, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.

The witness at the least quartic population size uses eight aperture types. That size is 1769472, which is 5 modulo 7. The quintic minimum uses the following thirteen distinct positive apertures, with their multiplicities in parentheses. 27/34 (9371812), 7/9 (1328204), 37/49 (76754), 11/16 (1307867), 2/3 (1463656), 15/23 (6532392), 31/53 (6394006), 4/7 (1669713), 21/38 (3775853), 1/2 (2402956), 3/7 (5422842), 2/5 (4948239), 1/3 (4850922).

For each listed aperture, its native clock speed lies strictly inside the support interval. Counting each speed with the indicated multiplicity, the power sums in degrees 0 through 5 are 49545216, 24772608, 14192640, 8902656, 29623104/5 and 4102560. Concatenating copies gives every positive multiple, and the empty list gives the zero case.

The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1548 . The exact table and residue arguments are given at https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7430806946 .

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/OctarconNativeQuinticPopulation.native_quintic_population_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation](../OctarconNativeQuarticPopulation.md)
