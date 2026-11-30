# The necessary bound for a full projective character spectrum

## Abstract

A full codimension-r character spectrum requires n − r + 1 < 2^(k − r + 1).

**Theorem 1.1 (Necessity in Li–Li–Luo Problem 5.1).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] [\operatorname{FiniteDimensional}\left(K, E\right)] \forall \left(v : I \to E\right), \left(\forall \left(i : I\right), v\left(i\right) \neq 0\right) \Rightarrow \operatorname{span}\left(K, \operatorname{range}\left(v\right)\right) = \operatorname{top} \Rightarrow \forall \left(r : \mathbb{N}\right), r \le \operatorname{finrank}\left(K, E\right) \Rightarrow \left(\forall \left(m : \mathbb{N}\right), m \le \operatorname{Fintype}.\operatorname{card}\left(I\right) - r \Rightarrow \exists \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{finrank}\left(K, W\right) = \operatorname{finrank}\left(K, E\right) - r \land \operatorname{mass}\left(v, W\right) = m\right) \Rightarrow \operatorname{Fintype}.\operatorname{card}\left(I\right) - r + 1 < 2^{\operatorname{finrank}\left(K, E\right) - r + 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.fullSpectrumBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shitao Li, Yang Li, Gaojun Luo (2026). *Extremal character spectra of finite projective systems*. URL: <https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1>.

*Commentary.*

Shitao Li, Yang Li and Gaojun Luo ask in arXiv:2610.42006v1, §5, Problem 5.1, whether an r-full projective system can exist at or above this threshold in the range 2 ≤ r ≤ k − 2, including outside the common-flat configuration of Proposition 3.3.

Over the finite field of order q, a nonzero vector at each index represents one occurrence in a projective multiset of size n. Spanning over the field gives rank k. A codimension-r flat comes from a vector subspace of rank k − r, and its character is the sum of the multiplicities on the flat. Realizing the masses 0 through n − r is equivalent to realizing the complementary characters r through n.

The theorem applies over any field, with r a natural number at most the ambient dimension. Each required mass may be realized by a different subspace. Proposition 3.3 of the paper requires all realizing flats to be hyperplanes of one projective (k − r)-flat containing all but r − 1 occurrences. The bound here follows from fullness alone for the spanning family of nonzero representatives.

Start at a rank-(k − r) subspace of mass n − r. The r occurrences outside it can increase rank by at most r, so its own occurrences span it. For each supported subspace of positive rank encountered in the descent, fullness supplies a comparison subspace of mass one less. The rank descent theorem bounds the next deficit by twice the current deficit plus two. The initial deficit is zero, and the zero subspace has no occurrences, so n − r is at most 2^(k − r + 1) − 2.

Li, Li and Luo establish sufficiency in Theorem 1.2(i). For 1 ≤ r ≤ k ≤ n over a finite field they construct a full system whenever the strict inequality holds. Their construction and the necessity above give the criterion in Conjecture 1.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.fullSpectrumBound`
- Dependency: [D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent](RankDescent.md)
