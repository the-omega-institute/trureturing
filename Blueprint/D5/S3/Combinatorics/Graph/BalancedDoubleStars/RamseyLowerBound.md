# A lower bound for the balanced double-star Ramsey ratio

## Abstract

The Greenwood–Gleason coloring bounds the balanced three-color double-star threshold from below.

**Theorem 1.1 (The finite threshold).**

$$\forall a \in \mathbb{N},\; 7 \le a \Rightarrow 2 \cdot a + 2 + 2 \cdot \left\lfloor\frac{2 \cdot a + 1}{14}\right\rfloor \le R\left(a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound.ramsey_ge_sixteen_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

R(a) is the least complete host order forcing an ordinary copy of D(a,a) with one color omitted on all tree edges. For a ≥ 7, take q = floor((2a+1)/14) and N = 2a+1+2q. Partition the host by residues modulo sixteen. Color between classes by the Greenwood–Gleason cubic-coset coloring of GF(16) and use color zero within classes. Since 16q ≤ N, every residue class has at least q vertices. For an eligible center edge, distinct center classes have two common neighbor classes in the omitted color. Equal center classes have five such classes. The centers and at least 2q common neighbors are unavailable as leaves. The remaining vertices number at most 2a−1, below the 2a distinct leaves needed. This host avoids the copy and gives R(a) ≥ N+1. [Greenwood and Gleason, Section 4, Theorem 4](https://doi.org/10.4153/CJM-1955-001-4).

**Theorem 1.2 (The bound on the limiting ratio).**

$$\frac{(16 : \mathbb{R})}{7} \le \operatorname{sup}\left(\{\frac{((R\left((m - 1 : \mathbb{N})\right) - 1 : \mathbb{N}) : \mathbb{R})}{(m : \mathbb{R})} \mid m \in \mathbb{N}, 2 \le m\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound.sixteen_sevenths_le_ramsey_ratio_sup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The natural quotient in the finite bound gives 16a ≤ 7R(a) for every a ≥ 7. Casting that inequality and dividing by 7a bounds the real ratio R(a)/a from below by 16/7. The convergence theorem transfers the eventual bound to its exact real supremum. Both predecessor subtractions in the supremum are in the naturals, before the numerator is cast. Together with the upper bound 5/2, this places the limit in [16/7, 5/2]. The exact value remains open. [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound.ramsey_ge_sixteen_class`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound.sixteen_sevenths_le_ramsey_ratio_sup`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit](RamseyLimit.md)
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound](RamseyUpperBound.md)
- Dependency: [D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor](../DoubleStars/StarDominantThreeColor.md)
