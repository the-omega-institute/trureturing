# Native clock populations through degree 4

## Abstract

Classify the sizes of supported native clock populations matching the first 4 retention moments.

**Theorem 1.1 (Divisibility from moments 2 and 4).**

$$\forall N \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{Q}\right),\; \left(\operatorname{NativeList}\left(L\right) \land \left(\operatorname{PowerSum}\left(L, 2\right) = \frac{55N}{192} \land \operatorname{PowerSum}\left(L, 4\right) = \frac{2449N}{20480}\right)\right) \Rightarrow 1769472 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.

For a native x = A/D with A² + B² = D² and D coprime to 6, the residue checks show that 12 divides AB. Therefore (x⁴ − x²)/144 equals −(AB/12)²/D⁴ and has denominator coprime to 6. Its sum is −10253N/(5 · 1769472). Since 10253 is coprime to 1769472, the population size must be divisible by 1769472.

**Theorem 1.2 (The admissible population sizes).**

$$\forall N \in \mathbb{N},\; \operatorname{QuarticPopulation}\left(N\right) \Leftrightarrow 1769472 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_population_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

QuarticPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7. The first 4 raw power sums are N/2, 55N/192, 23N/128 and 2449N/20480, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.

At the first positive size, the apertures and their multiplicities are 7/9 (460148), 3/4 (30850), 2/3 (149526), 4/7 (394533), 1/2 (200234), 11/23 (224800), 6/17 (173225), 1/3 (136156). They are strictly supported and give raw power sums 884736, 506880, 317952, 1057968/5. Concatenating copies gives every positive multiple, and the empty list gives the zero case.

The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1546 .

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OctarconNativeQuarticPopulation.native_quartic_population_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation](OctarconNativeCubicPopulation.md)
