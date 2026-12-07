# Signed Weighted LGV: Determinant

## Abstract

The terminal determinant expansion and cancellation helpers directly consume the pinned Mathlib determinant, product-sum, sigma-sum, subtype-sum and involution APIs. The signed quiver theorem consumes this algebra together with the concrete collision involution.

**Theorem 1.1 (prod matrix apply eq sum familyWeight).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Determinant.prod_matrix_apply_eq_sum_familyWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Determinant.prod_matrix_apply_eq_sum_familyWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

For a fixed permutation, the product of the corresponding path-matrix entries expands as the sum of weights of all path families realizing that permutation.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem prod_matrix_apply_eq_sum_familyWeight [CommSemiring R] (N : FinitePathNetwork R ι) (σ : Equiv.Perm ι) : (∏ i : ι, N.matrix i (σ i)) = ∑ family : N.PathFamily σ, N.familyWeight family.

**Theorem 1.2 (det matrix eq sum pathFamilies).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_pathFamilies`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_pathFamilies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The determinant of the path matrix as a signed sum over permutations and path families.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem det_matrix_eq_sum_pathFamilies [CommRing R] (N : FinitePathNetwork R ι) : Matrix.det N.matrix = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • (∑ family : N.PathFamily σ, N.familyWeight family).

**Theorem 1.3 (det matrix eq sum signedPathFamilies).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_signedPathFamilies`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_signedPathFamilies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The determinant of the path matrix as a single signed sum over all path families with their realized permutation.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem det_matrix_eq_sum_signedPathFamilies [CommRing R] (N : FinitePathNetwork R ι) : Matrix.det N.matrix = ∑ family : N.SignedPathFamily, N.signedFamilyWeight family.

**Theorem 1.4 (det matrix eq sum goodFamilies of bad involution).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_goodFamilies_of_bad_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_goodFamilies_of_bad_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

LGV cancellation form. If the complement of Good has a sign-reversing involution, then the determinant is the signed sum over the good path families only. In the classical theorem, Good will be the vertex-disjoint path families, and the involution is the first-intersection tail swap.

All universe levels are arbitrary. Names are interpreted in LGV.FinitePathNetwork. Section notation: variable {R : Type u} {ι : Type v}; variable [Fintype ι] [DecidableEq ι]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem det_matrix_eq_sum_goodFamilies_of_bad_involution [CommRing R] (N : FinitePathNetwork R ι) (Good : N.SignedPathFamily → Prop) [DecidablePred Good] (swap : {family : N.SignedPathFamily // ¬ Good family} → {family : N.SignedPathFamily // ¬ Good family}) (hcancel : ∀ b, N.signedFamilyWeight b.1 + N.signedFamilyWeight (swap b).1 = 0) (hfixed : ∀ b, N.signedFamilyWeight b.1 ≠ 0 → swap b ≠ b) (hinvol : ∀ b, swap (swap b) = b) : Matrix.det N.matrix = ∑ family : {family : N.SignedPathFamily // Good family}, N.signedFamilyWeight family.1.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_goodFamilies_of_bad_involution`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_pathFamilies`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Determinant.det_matrix_eq_sum_signedPathFamilies`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Determinant.prod_matrix_apply_eq_sum_familyWeight`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Finite](Finite.md)
