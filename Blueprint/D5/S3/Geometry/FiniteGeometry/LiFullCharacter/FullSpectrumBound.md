# The necessary bound for a full projective character spectrum

## Abstract

A full codimension-r character spectrum requires n − r + 1 < 2^(k − r + 1).

**Theorem 1.1 (Necessity in Li–Li–Luo Problem 5.1).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] \forall \left(v : I \to E\right), \operatorname{span}\left(K, \operatorname{range}\left(v\right)\right) = \operatorname{top} \Rightarrow \forall \left(r : \mathbb{N}\right), r \le \operatorname{finrank}\left(K, E\right) \Rightarrow \left(\forall \left(m : \mathbb{N}\right), m \le \operatorname{Fintype}.\operatorname{card}\left(I\right) - r \Rightarrow \exists \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{finrank}\left(K, W\right) = \operatorname{finrank}\left(K, E\right) - r \land \operatorname{mass}\left(v, W\right) = m\right) \Rightarrow \operatorname{Fintype}.\operatorname{card}\left(I\right) - r + 1 < 2^{\operatorname{finrank}\left(K, E\right) - r + 1}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.full_spectrum_bound` (`✓ std3`). ∎

*Resolves.* `Problems/li-li-luo-full-projective-character-spectrum` (proved) by `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.full_spectrum_bound`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"li-li-luo-full-projective-character-spectrum","declaration_gid":"D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.full_spectrum_bound","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shitao Li, Yang Li, Gaojun Luo (2026). *Extremal character spectra of finite projective systems*. URL: <https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1>.

*Commentary.*

Problem 5.1 asks whether an r-full projective system can exist at or above this threshold in the range 2 ≤ r ≤ k − 2, including outside the common-flat configuration of Proposition 3.3.

Over the finite field of order q, a nonzero vector at each index represents one occurrence in a projective multiset of size n. Spanning over the field gives rank k. A codimension-r flat comes from a vector subspace of rank k − r, and its character is the sum of the multiplicities on the flat. Realizing the masses 0 through n − r is equivalent to realizing the complementary characters r through n.

The theorem applies over any field, with r a natural number at most the ambient rank. The finite spanning family gives the ambient space finite dimension. The mass-zero case of fullness forces every vector to be nonzero, since a zero vector would contribute to every subspace. Each required mass may be realized by a different subspace. Proposition 3.3 of the paper treats the case where all realizing flats are hyperplanes of one projective (k − r)-flat containing all but r − 1 occurrences.

Start at a rank-(k − r) subspace of mass n − r. The r occurrences outside it can increase rank by at most r, so its own occurrences span it. For each supported subspace of positive rank encountered in the descent, fullness supplies a comparison subspace of mass one less. The step below bounds the next deficit by twice the current deficit plus two. The initial deficit is zero, and the zero subspace has no occurrences, so n − r is at most 2^(k − r + 1) − 2.

Li, Li and Luo establish sufficiency in Theorem 1.2(i). For 1 ≤ r ≤ k ≤ n over a finite field, they start with an ordinary full-spectrum system of rank k − r + 1 and size n − r + 1 from Theorem 2.2. Proposition 3.2 adds r − 1 independent occurrences in a complementary summand. Their construction and the necessity above give the criterion in Conjecture 1.

**Definition 1.2 (Mass of a subspace).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] \forall \left(v : I \to E\right), \forall \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{mass}\left(v, W\right) = \operatorname{Finset}.\operatorname{card}\left(\operatorname{Finset}.\operatorname{filter}\left(\left(\Lambda \left(i : I\right), v\left(i\right) \in W\right), \operatorname{Finset}.\operatorname{univ}\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.mass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each index contributes one to the mass if its vector belongs to the subspace. Separate indices count separately even when their vectors are equal or represent the same projective point.

**Definition 1.3 (Supported subspace).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall \left(v : I \to E\right), \forall \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{Supported}\left(v, W\right) \iff \operatorname{span}\left(K, v '' \{i : I \mid v\left(i\right) \in W\}\right) = W$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.Supported` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A subspace is supported when the vectors at the indices it contains generate the entire subspace. This predicate is defined for arbitrary index types and arbitrary ambient dimension.

## One step of rank descent

The finite family spans the ambient space and may contain zero vectors. The subspace V is supported and has positive rank. The comparison subspace F has mass exactly one less than V, so their intersection has smaller rank than V. Both mass bounds use the size of the index type minus the codimension of F. All displayed subtractions are in the natural numbers.

$$
\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] \forall \left(v : I \to E\right), \operatorname{span}\left(K, \operatorname{range}\left(v\right)\right) = \operatorname{top} \Rightarrow \forall \left(V F : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{Supported}\left(v, V\right) \Rightarrow 0 < \operatorname{finrank}\left(K, V\right) \Rightarrow \operatorname{mass}\left(v, F\right) = \operatorname{mass}\left(v, V\right) - 1 \Rightarrow \exists \left(V' : \operatorname{Submodule}\left(K, E\right)\right), V' \le V \land \operatorname{Supported}\left(v, V'\right) \land \operatorname{finrank}\left(K, V'\right) + 1 = \operatorname{finrank}\left(K, V\right) \land 2 \cdot \operatorname{mass}\left(v, V\right) \le \left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) + 2 + \operatorname{mass}\left(v, V'\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) - \operatorname{mass}\left(v, V'\right) \le 2 \cdot \left(\left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) - \operatorname{mass}\left(v, V\right)\right) + 2
$$

Positive rank is needed for the step. With an empty family in the zero space and V = F = 0, the comparison mass equality holds by truncated subtraction and no subspace has rank one less than V.

The occurrences outside the sum of V and F span the quotient by that sum. The dimension identity for the sum and intersection, together with inclusion-exclusion on the occurrence indices, gives a lower bound on the mass of the intersection. The span of the occurrences in the intersection has the same mass. Extend this span inside V by independent occurrences until it has rank one less than V. Each added occurrence increases the mass by at least one.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.Supported`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.full_spectrum_bound`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.mass`
