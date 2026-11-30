# Rank descent for the mass of a spanning family

## Abstract

A comparison subspace with one fewer occurrence gives a supported subspace of rank one less with a controlled deficit.

**Definition 1.1 (Mass of a subspace).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] \forall \left(v : I \to E\right), \forall \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{mass}\left(v, W\right) = \operatorname{Finset}.\operatorname{card}\left(\operatorname{Finset}.\operatorname{filter}\left(\left(\Lambda \left(i : I\right), v\left(i\right) \in W\right), \operatorname{Finset}.\operatorname{univ}\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.mass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each index contributes one to the mass if its vector belongs to the subspace. Separate indices count separately even when their vectors are equal or represent the same projective point.

**Definition 1.2 (Supported subspace).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] \forall \left(v : I \to E\right), \forall \left(W : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{Supported}\left(v, W\right) \iff \operatorname{span}\left(K, v '' \{i : I \mid v\left(i\right) \in W\}\right) = W$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.Supported` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A subspace is supported when the vectors at the indices it contains generate the entire subspace. This predicate is defined for arbitrary index types and arbitrary ambient dimension.

**Theorem 1.3 (One step of rank descent).**

$$\forall \left(K E I : \operatorname{Type}\right), [\operatorname{Field}\left(K\right)] [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(K, E\right)] [\operatorname{FiniteDimensional}\left(K, E\right)] [\operatorname{Fintype}\left(I\right)] \forall \left(v : I \to E\right), \operatorname{span}\left(K, \operatorname{range}\left(v\right)\right) = \operatorname{top} \Rightarrow \forall \left(V F : \operatorname{Submodule}\left(K, E\right)\right), \operatorname{Supported}\left(v, V\right) \Rightarrow 0 < \operatorname{finrank}\left(K, V\right) \Rightarrow \operatorname{mass}\left(v, F\right) = \operatorname{mass}\left(v, V\right) - 1 \Rightarrow \exists \left(V' : \operatorname{Submodule}\left(K, E\right)\right), V' \le V \land \operatorname{Supported}\left(v, V'\right) \land \operatorname{finrank}\left(K, V'\right) + 1 = \operatorname{finrank}\left(K, V\right) \land 2 \cdot \operatorname{mass}\left(v, V\right) \le \left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) + 2 + \operatorname{mass}\left(v, V'\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) - \operatorname{mass}\left(v, V'\right) \le 2 \cdot \left(\left(\operatorname{Fintype}.\operatorname{card}\left(I\right) - \left(\operatorname{finrank}\left(K, E\right) - \operatorname{finrank}\left(K, F\right)\right)\right) - \operatorname{mass}\left(v, V\right)\right) + 2$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.exists_rankDescent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family spans the finite-dimensional ambient space. The subspace V is supported and has positive rank. The comparison subspace F has mass exactly one less than V, so their intersection has smaller rank than V. Both mass bounds use the size of the index type minus the codimension of F. All displayed subtractions are in the natural numbers.

The occurrences outside the sum of V and F span the quotient by that sum. The dimension identity for the sum and intersection, together with inclusion-exclusion on the occurrence indices, gives a lower bound on the mass of the intersection. The span of the occurrences in the intersection has the same mass. Extend this span inside V by independent occurrences until it has rank one less than V. Each added occurrence increases the mass by at least one.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.Supported`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.exists_rankDescent`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.mass`
