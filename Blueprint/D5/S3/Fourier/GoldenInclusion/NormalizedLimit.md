# Nonconvergence of the normalized golden cosine inclusion length

## Abstract

Two Fibonacci-scale subsequences have distinct limits for the normalized real inclusion length of the golden cosine sum.

Przybylski’s arXiv:2611.00973v3, §8.8 Question 3, asks whether the right-hand limit of the tolerance times the inclusion length exists at scale u = 1. Here φ = (1 + √5)/2, and the inclusion length is the infimum of positive lengths for which every closed real interval contains a real shift whose uniform translation error over all real evaluation times is at most the tolerance. The directional seminorm D is cosineDirectionalNorm from the concrete cosine local model. https://arxiv.org/html/2611.00973v3#Thmquestion3

**Definition 1.1 (Fibonacci-scale tolerance).**

$$\forall (\kappa: \mathbb{R}) (c: \mathbb{R}) (j: \mathbb{N}), \varepsilon\left(\kappa, c, j\right)=\frac{\kappa c}{2}(\varphi^{-1})^{j}$$

*Formalization.* `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.fibonacciTolerance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For arbitrary real κ and c and natural j, write ε(κ,c,j) for fibonacciTolerance κ c j. Its value is (κc/2) times the jth power of the inverse golden ratio. Positivity follows when κ and c are positive.

**Theorem 1.2 (Distinct normalized limits at two scales).**

$$\begin{aligned}\exists (s_{0}: \mathbb{R}) (\kappa: \mathbb{R}),\\\kappa=\operatorname{D}\left(s_{0}, \varphi s_{0}+1\right) \land 0<\kappa \land\\(\forall (s: \mathbb{R}), \kappa\le \operatorname{D}\left(s, \varphi s+1\right)) \land\\\varepsilon\left(\kappa, \frac{5}{4}, j\right)\to_{j\to\infty}0^{+} \land \varepsilon\left(\kappa, \frac{3}{2}, j\right)\to_{j\to\infty}0^{+} \land\\\lim_{j\to\infty} \varepsilon\left(\kappa, \frac{5}{4}, j\right)\operatorname{L}\left(\varepsilon\left(\kappa, \frac{5}{4}, j\right)\right)=\frac{\kappa \frac{5}{4}\varphi^{2}}{2\sqrt{5}} \land\\\lim_{j\to\infty} \varepsilon\left(\kappa, \frac{3}{2}, j\right)\operatorname{L}\left(\varepsilon\left(\kappa, \frac{3}{2}, j\right)\right)=\frac{\kappa \frac{3}{2}\varphi^{2}}{2\sqrt{5}} \land\\\frac{\kappa \frac{5}{4}\varphi^{2}}{2\sqrt{5}}<\frac{\kappa \frac{3}{2}\varphi^{2}}{2\sqrt{5}}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_distinct_subsequence_limits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

There exist real s₀ and κ such that κ equals D(s₀,φs₀+1), κ is positive, and κ is at most D(s,φs+1) for every real s. With this same attained minimum, both tolerance sequences for c = 5/4 and c = 3/2 tend to zero through strictly positive values as the natural index tends to infinity. The normalized inclusion lengths along them tend to κ(5/4)φ²/(2√5) and κ(3/2)φ²/(2√5), respectively, and the first constant is strictly smaller than the second.

The concrete cosine transverse window theorem supplies the common minimum and positive constants A and B. For any fixed 1 < c < φ, the inner and outer full widths are cφ⁻ʲ minus and plus 2Bε(κ,c,j)². Eventually both lie strictly between φ⁻ʲ and φ^(1−j). The golden window gap theorem then gives integer return gap F(j+2) for each window. Every inner return has a real almost period within Aε, and every real almost period is within Aε of an outer return. Moving each point by this distance changes a covering-length bound by at most 2Aε. The inclusion length differs from F(j+2) by at most 2Aε eventually. Binet’s formula gives φ⁻ʲF(j+2) tending to φ²/√5, while the normalized comparison error is at most 2Aε² and tends to zero. Both 5/4 and 3/2 are strictly inside the required window.

**Theorem 1.3 (The positive right-hand limit does not exist).**

$$\neg \exists (l: \mathbb{R}), \lim_{\varepsilon\to 0^{+}} \varepsilon \operatorname{L}\left(\varepsilon\right)=l$$

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_no_limit` (`✓ std3`). ∎

*Resolves.* `Problems/przybylski-2026-golden-inclusion-length` (refuted) by `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_no_limit`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"przybylski-2026-golden-inclusion-length","declaration_gid":"D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_no_limit","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

Suppose the normalized inclusion length had a real limit l as the tolerance tends to zero from above. Composing that convergence with each of the two positive tolerance sequences would give l as the limit of both normalized sequences. Uniqueness of real limits contradicts their strict ordering. This gives a negative answer to Question 3 for the scale-one cosine sum with the stated real closed-interval inclusion length.

## References

- Truth anchor: `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_distinct_subsequence_limits`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.cosine_normalized_no_limit`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/NormalizedLimit.fibonacciTolerance`
- Dependency: [D5/S3/Fourier/GoldenInclusion/CosineLocalModel](CosineLocalModel.md)
- Dependency: [D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap](GoldenOrbitGap.md)
