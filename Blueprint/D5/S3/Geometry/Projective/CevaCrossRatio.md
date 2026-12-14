# Cross-ratios for the Ceva coefficient

## Abstract

One common covector gives projective line cross-ratios whose product is the real affine Ceva coefficient.

**Theorem 1.1 (The real affine factorization and its projective transport).**

Lean statement: `D5/S3/Geometry/Projective/CevaCrossRatio.affine_ceva_eq_prod_crossRatios`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Projective/CevaCrossRatio.affine_ceva_eq_prod_crossRatios` (`✓ std3`). ∎

*Resolves.* `Problems/karpenkov-schulze-2026-ceva-cross-ratios` (proved) by `D5/S3/Geometry/Projective/CevaCrossRatio.affine_ceva_eq_prod_crossRatios`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"karpenkov-schulze-2026-ceva-cross-ratios","declaration_gid":"D5/S3/Geometry/Projective/CevaCrossRatio.affine_ceva_eq_prod_crossRatios","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Oleg Karpenkov and Bernd Schulze (2026). *Phantoms of frameworks and their stressability*. URL: <https://arxiv.org/abs/2612.13977v1>.

*Commentary.*

Karpenkov and Schulze ask in Problem 2.11, p. 8, “Can the Ceva coefficient be written as a product of cross-ratios in a natural way?” The cycle has N = m + 3 vertices. The affine dimension is n = d + 1 ≥ 2 and each vertex has d frame points. Append a last coordinate of 1 to every vertex and frame point as in Remark 2.2. The resulting determinant has the two edge vertices first, in cyclic order, followed by the frame columns. Definition 2.4 requires both edge brackets to be nonzero and puts the successor's frame in the numerator.

Write Pᵢ for the lifted vertex, Qᵢ for its lifted frame and Fᵢ(x) = [x, Pᵢ, Qᵢ]. For a common covector h nonzero on all Pᵢ, the pencil (h, Fᵢ) is surjective onto ℝ². Indeed Pᵢ maps to a nonzero point on the first axis and the image of Pᵢ₊₁ has nonzero second coordinate. This identifies the quotient by ker h ∩ ker Fᵢ with ℝ². In its projectivization take O = [1:0], I = [0:1], R as the reflection [a:b] ↦ [a:−b] of the projected predecessor, and S as the projected successor.

Use cr(O,I;R,S) = det(O,R) det(I,S) / (det(I,R) det(O,S)). Each choice of nonzero representative scales the numerator and denominator by the same amount. The two neighbors are off both axes, so the only possible collision is R = S, which gives a factor equal to 1. Retaining exactly the indices with four distinct points gives ordinary projective line cross-ratios. An empty product contributes 1.

In the coordinate Fᵢ/h, the factor is −(Fᵢ(Pᵢ₋₁)/Fᵢ(Pᵢ₊₁)) · (h(Pᵢ₊₁)/h(Pᵢ₋₁)). The h-ratios cancel around the cycle by reindexing. Reindexing the numerator brackets of Definition 2.4 and swapping the first two columns of each denominator yields the remaining signed ratios. The last-coordinate covector gives the affine formula, and every admissible common covector gives the same filtered product.

Under an invertible homogeneous linear map A, transport h by composition with A⁻¹. The first pencil coordinate is preserved and the second is multiplied by det A. This diagonal map of the quotient commutes with reflection and preserves the cross-ratio and the retained indices. Independently rescaling a vertex lift scales its image as a neighbor and rescales its associated Fᵢ by a common multiplier. Rescaling a frame lift or h likewise changes only a common pencil coordinate scale. The factors are thus natural for the projective data with the common auxiliary hyperplane transported. Changing that hyperplane alone can change individual factors and which ones are retained.

## References

- Truth anchor: `D5/S3/Geometry/Projective/CevaCrossRatio.affine_ceva_eq_prod_crossRatios`
