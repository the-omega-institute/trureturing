# Overlap of Coordinate Projections

## Abstract

The support and rank of two coordinate projectors composed in either order.

Let the matrix indices form a finite type with decidable equality. Over a field K, the projector P with subscript K is diagonal with entry one on the indices in S and zero elsewhere. The function intersection below returns the indices belonging to both of its arguments.

**Theorem 1.1 (Intersecting the retained coordinates).**

$$\forall (\iota, K : Type) [\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\iota\right)] [\operatorname{Field}\left(K\right)], \forall (S, T : \operatorname{Finset}\left(\iota\right)), \operatorname{rank}\left(P_{K}\left(S\right)\right) = \operatorname{card}\left(S\right) \land \operatorname{rank}\left(P_{K}\left(T\right)\right) = \operatorname{card}\left(T\right) \land P_{K}\left(S\right) \cdot P_{K}\left(T\right) = P_{K}\left(\operatorname{intersection}\left(S, T\right)\right) \land P_{K}\left(T\right) \cdot P_{K}\left(S\right) = P_{K}\left(\operatorname{intersection}\left(S, T\right)\right) \land \operatorname{rank}\left(P_{K}\left(S\right) \cdot P_{K}\left(T\right)\right) = \operatorname{card}\left(\operatorname{intersection}\left(S, T\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap.overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a diagonal product, each diagonal entry is the product of the two input entries. It equals one exactly on the intersection. The rank of a diagonal matrix is the number of its nonzero diagonal entries.

For the three-axis example, each digit is in {0, 1, 2, 3}. The block convention places the low bits of the digits in positions 0–2 and the high bits in positions 3–5, with the axes ordered by increasing significance in each block. The Morton convention reads the digits directly as a base-four number. For either such address map f, U is the image under f of the words with all digits in {0, 3}. Put D = P(U) over K and write P(i) for the projector over K on the singleton {i}. The dephase map acts on words by zeroing the other coordinates.

**Theorem 1.2 (Zero composite at 42 and survival on the support).**

$$\forall (f : \operatorname{Word}\left(4\right) \to \operatorname{Fin}\left(64\right)), (f = blockAddress \lor f = mortonAddress) \longrightarrow (\forall (K : Type) [\operatorname{Field}\left(K\right)], \operatorname{rank}\left(D\right) = 8 \land \operatorname{rank}\left(P\left(42\right)\right) = 1 \land P\left(42\right) \cdot D = 0 \land D \cdot P\left(42\right) = 0 \land 0 \in U \land (\forall i \in U, \operatorname{rank}\left(P\left(i\right)\right) = 1 \land P\left(i\right) \cdot D = P\left(i\right) \land D \cdot P\left(i\right) = P\left(i\right)) \land (\forall (v : \operatorname{Fin}\left(64\right) \to K), \forall (w : \operatorname{Word}\left(4\right)), \operatorname{mulVec}\left(D, v\right)\left(f\left(w\right)\right) = \operatorname{dephase}\left(v \circ f, w\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap.addressedProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Successive remainders and quotients recover the digits of each address. The diagonal set therefore keeps its eight elements under either map. In the block convention the low and high bits of every retained digit agree, so U consists of the multiples of nine from 0 to 63. In the Morton convention U = {0, 3, 12, 15, 48, 51, 60, 63} by taking the subset sums of 3, 12 and 48. Every Morton address on the diagonal has remainder 0 or 3 modulo four. Both supports contain 0 and omit 42. The intersection with a singleton is empty if the index is absent and otherwise gives the singleton itself. Address injectivity lets us use the diagonal test of dephase after reindexing.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap.addressedProjection`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap.overlap`
- Dependency: [D5/S0/Conventions/PairedRadixAddresses](../../../S0/Conventions/PairedRadixAddresses.md)
