# Simplicity of the even Wachs polytopes

## Abstract

The ordinary and signed even Wachs polytopes are simple in their original window coordinates.

The ordinary family consists of windows of length 2m in the symmetric group. The signed family uses the positive-position windows of permutations of the nonzero signed integers of absolute value at most 2m that commute with negation. In both cases the inverse positions of each positive pair of consecutive values must be adjacent in the original integer order. For each position pair, the invertible coordinate map takes its mean and its second entry minus its first entry. Its inverse subtracts or adds half the difference to the mean. The mean weights are 3/2, 7/2, and so on up to 2m minus 1/2. The two results concern Conjectures 6.3 and 6.4 of the cited arXiv version.

**Theorem 1.1 (Incident one-dimensional faces).**

$$\forall E \in Type,\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{R}, E\right)] \forall P \in \operatorname{Set}\left(E\right),\; \forall F \in \operatorname{Set}\left(E\right),\; \forall v \in E,\; (\exists! s:\operatorname{EdgeAt}\left(P, v\right),\operatorname{val}\left(s\right) = F) \Leftrightarrow ((v\in F) \land ((\operatorname{Convex}\left(F\right)) \land ((F\subseteq P) \land ((\forall x \in E,\; (x\in P) \Rightarrow (\forall y \in E,\; (y\in P) \Rightarrow (\forall z \in E,\; (z\in F) \Rightarrow ((z\in \operatorname{openSegment}\left(x, y\right)) \Rightarrow ((x\in F) \land (y\in F)))))) \land (\operatorname{affdim}\left(F\right) = 1)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.edgeAt_iff_incident_oneFace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Here val sends the edge subtype to its underlying subset. The open segment condition says that when an interior point of a segment in the hull belongs to the face, both endpoints belong to it. The affine dimension is the real rank of the direction of the affine span.

**Theorem 1.2 (The ordinary even Wachs hull).**

$$\forall m \in \mathbb{N},\; (0<m) \Rightarrow ((\operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right) = \operatorname{G}\left(m\right)) \land ((\operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right)\right) = \operatorname{A}\left(m\right)\times \operatorname{C}\left(m\right)) \land ((\operatorname{affdim}\left(\operatorname{P}\left(m\right)\right) = 2m - 1) \land ((\operatorname{IsSimple}\left(\operatorname{P}\left(m\right)\right)) \land (\forall v \in \operatorname{OrdinaryWindow}\left(m\right),\; (v\in \operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right)) \Rightarrow ((\operatorname{Finite}\left(\operatorname{EdgeAt}\left(\operatorname{P}\left(m\right), v\right)\right)) \land (\operatorname{card}\left(\operatorname{EdgeAt}\left(\operatorname{P}\left(m\right), v\right)\right) = 2m - 1)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.ordinary_original` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Use P for the ordinary window hull, G for its generators, and T for its pair mean and difference map. A is the set of all permutations of the block means and C is the set of all difference sign vectors. The invertible map sends all vertices onto the full product. The mean orbit contributes m minus one axes and the cube contributes m axes through each vertex. For m = 1 the ordinary hull is a segment, with its whole hull as the unique incident one-dimensional face.

**Theorem 1.3 (The signed even Wachs hull).**

$$\forall m \in \mathbb{N},\; (0<m) \Rightarrow ((\operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right) = \operatorname{G}\left(m\right)) \land ((\operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right)\right) = \operatorname{A}\left(m\right)\times \operatorname{C}\left(m\right)) \land ((\operatorname{affdim}\left(\operatorname{P}\left(m\right)\right) = 2m) \land ((\operatorname{IsSimple}\left(\operatorname{P}\left(m\right)\right)) \land (\forall v \in \operatorname{SignedWindow}\left(m\right),\; (v\in \operatorname{extremePoints}\left(\operatorname{P}\left(m\right)\right)) \Rightarrow ((\operatorname{Finite}\left(\operatorname{EdgeAt}\left(\operatorname{P}\left(m\right), v\right)\right)) \land (\operatorname{card}\left(\operatorname{EdgeAt}\left(\operatorname{P}\left(m\right), v\right)\right) = 2m)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.signed_original` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Use P for the convex hull of the signed generators G and T for the signed pair map. A is the signed permutation orbit of the positive block weights and C is the set of cube corners. The smallest-mean sign flip adds one axis to the adjacent-swap axes. Together with the cube axes this gives degree twice m. For m = 1 the signed hull has intrinsic dimension two.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.edgeAt_iff_incident_oneFace`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.ordinary_original`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/Simplicity.signed_original`
- Dependency: [D5/S3/Combinatorics/Permutation/Wachs/OrbitSimplicity](OrbitSimplicity.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct](OrdinaryProduct.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Wachs/SignedProduct](SignedProduct.md)
