# Fourth-root spectral monotonicity

## Abstract

Fourth-root spectral comparison under pair mixing and positive T-transform chains.

**Theorem 1.1 (Increase through pair equalization).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strictMonoOn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strictMonoOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

Fix any finite vector of nonnegative remaining roots and let a > b > 0. Along (a-t,b+t) the ratio is strictly increasing on the closed interval from zero through (a-b)/2. In its interior the root difference and the sixth moment are positive. The polynomial factor is positive by the qubit factorization with no remaining coordinates and by the pure powers and sum of squares bound otherwise.

**Theorem 1.2 (Interior pair mixing).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strict_mix`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strict_mix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

For the same fixed roots and a > b > 0, replace the masses by ((1-w)a+wb,(1-w)b+wa) with 0 < w < 1. The ratio strictly increases. Up to weight one half this is an equalizing transfer. Beyond one half it interchanges the entries of the pair at weight 1-w.

**Definition 1.3 (Full spectral ratio).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

For a vector of n masses, let s_j be the sum of the jth powers of their fourth roots. With T = 2 n s_2 + s_1^2 and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2, the ratio is ((T^2 - Q) s_6 - 6 T s_8 + 18 s_10) / (16 s_6^2).

**Theorem 1.4 (Interior mixing of two spectrum entries).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_strict_mix`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_strict_mix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

All vector entries are positive. Select two distinct values and mix them by averaging the vector with its transposition at weight 0 < w < 1. Splitting both selected indices off the moment sum identifies the full expression with the pair ratio and leaves the other fourth roots fixed. The full ratio strictly increases.

**Theorem 1.5 (Comparison and equality along a positive chain).**

$$\forall (n : \mathbb{N}) (p q : \operatorname{Fin} n \to \mathbb{R}), (\forall k : \operatorname{Fin} n, 0 < p k) \to (\operatorname{ReflTransGen} \operatorname{IsTTransform} p q) \to \operatorname{spectralRatio} p \leq \operatorname{spectralRatio} q \land (\operatorname{spectralRatio} p = \operatorname{spectralRatio} q \iff \exists \pi : \operatorname{Perm} (\operatorname{Fin} n), q = p \circ \pi)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

ReflTransGen is finite reachability, including the empty chain. Each T-transform is a convex combination of its input and a transposition of it, so positivity propagates from p. Perm denotes permutations of the index set.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strictMonoOn`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.pairRatio_strict_mix`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_chain`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralMonotonicity.spectralRatio_strict_mix`
- Dependency: [D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer](FourthRootSpectralTransfer.md)
- Dependency: [D5/S3/Geometry/AlphaGeometry/MajorizationTransfer](MajorizationTransfer.md)
