# Native clock populations through degree 3

## Abstract

Classify the sizes of supported native clock populations matching the first 3 retention moments.

**Theorem 1.1 (Divisibility from moments 1 and 3).**

$$\forall N \in \mathbb{N},\; \forall L \in \operatorname{List}\left(\mathbb{Q}\right),\; \left(\operatorname{NativeList}\left(L\right) \land \left(\operatorname{PowerSum}\left(L, 1\right) = \frac{1N}{2} \land \operatorname{PowerSum}\left(L, 3\right) = \frac{23N}{128}\right)\right) \Rightarrow 1536 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

NativeList(L) means every element of L is a speed x = (q² − p²)/(q² + p²) for a reduced aperture p/q with 0 ≤ p ≤ q and q > 0. PowerSum(L,j) sums the j-th powers of the entries of L.

For a native x = A/D, the integral circle relation A² + B² = D² implies that A³ − AD² is divisible by 12 when D is coprime to 6. Consequently (x³ − x)/12 has a denominator coprime to 6. Its sum is −41N/1536, which forces 1536 to divide N.

**Theorem 1.2 (The admissible population sizes).**

$$\forall N \in \mathbb{N},\; \operatorname{CubicPopulation}\left(N\right) \Leftrightarrow 1536 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_population_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

CubicPopulation(N) requires a list of N native speeds x, each satisfying (8x − 4)² < 7. The first 3 raw power sums are N/2, 55N/192 and 23N/128, in order. For positive N, dividing each sum by N gives the corresponding equal-weight average.

At the first positive size, the apertures and their multiplicities are 29/37 (194), 7/9 (180), 2/3 (195), 7/11 (94), 3/5 (96), 4/7 (39), 23/41 (81), 1/2 (141), 9/19 (97), 19/43 (132), 12/31 (120), 5/14 (73), 1/3 (94). They are strictly supported and give raw power sums 768, 440, 276. Concatenating copies gives every positive multiple, and the empty list gives the zero case.

The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1541 .

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OctarconNativeCubicPopulation.native_cubic_population_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation](OctarconNativeClockPopulation.md)
