/- GID: D5/S3/Combinatorics/WeightedLGV/Determinant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/WeightedLGV/Determinant
   mirror-E: none(waiver:source-equivalent-ranked-quiver-lgv)
   anchors: [alexandersson2026leanlgv]
   utility: none
   digest: Source-equivalent concrete signed weighted LGV proof closure for finite ranked quivers. -/

/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson

Modified for trureturing: source-equivalent adoption of the selected signed
ranked-quiver proof closure; receiving module ownership and separation of the
terminal determinant algebra from finite-family data. Mathematical declarations
and proof bodies are preserved.
Source: PerAlexandersson/LeanLGV, commit
8a93de012a16f3429a28a7e54e13d693cfeb74e1.
Full supplier license: docs/reports/lgv-suppliers/LeanLGV-LICENSE.txt.
-/


import D5.S3.Combinatorics.WeightedLGV.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant algebra for finite weighted path families

The determinant expansion and sign-reversing cancellation consume the finite
family interface. The concrete signed quiver theorem imports this algebra
alongside its canonical collision construction.
-/

set_option Elab.async false

namespace LGV

open scoped BigOperators

noncomputable section

universe u v w x

namespace FinitePathNetwork

variable {R : Type u} {ι : Type v}
variable [Fintype ι] [DecidableEq ι]

/--
For a fixed permutation, the product of the corresponding path-matrix entries
expands as the sum of weights of all path families realizing that permutation.
-/
theorem prod_matrix_apply_eq_sum_familyWeight [CommSemiring R]
    (N : FinitePathNetwork R ι) (σ : Equiv.Perm ι) :
    (∏ i : ι, N.matrix i (σ i)) =
      ∑ family : N.PathFamily σ, N.familyWeight family := by
  change (∏ i : ι, ∑ p : N.Path i (σ i), N.weight p) =
      ∑ family : (∀ i : ι, N.Path i (σ i)), ∏ i : ι, N.weight (family i)
  exact Fintype.prod_sum (fun i (p : N.Path i (σ i)) => N.weight p)

/--
The determinant of the path matrix as a signed sum over permutations and path
families.
-/
theorem det_matrix_eq_sum_pathFamilies [CommRing R]
    (N : FinitePathNetwork R ι) :
    Matrix.det N.matrix =
      ∑ σ : Equiv.Perm ι,
        Equiv.Perm.sign σ •
          (∑ family : N.PathFamily σ, N.familyWeight family) := by
  calc
    Matrix.det N.matrix = Matrix.det N.matrix.transpose :=
      (Matrix.det_transpose N.matrix).symm
    _ = ∑ σ : Equiv.Perm ι,
        Equiv.Perm.sign σ •
          (∑ family : N.PathFamily σ, N.familyWeight family) := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      simp only [Matrix.transpose_apply]
      rw [prod_matrix_apply_eq_sum_familyWeight N σ]

/--
The determinant of the path matrix as a single signed sum over all path
families with their realized permutation.
-/
theorem det_matrix_eq_sum_signedPathFamilies [CommRing R]
    (N : FinitePathNetwork R ι) :
    Matrix.det N.matrix =
      ∑ family : N.SignedPathFamily, N.signedFamilyWeight family := by
  rw [det_matrix_eq_sum_pathFamilies]
  simp_rw [Finset.smul_sum]
  change (∑ σ : Equiv.Perm ι, ∑ family : N.PathFamily σ,
      Equiv.Perm.sign σ • N.familyWeight family) =
    ∑ family : (Σ σ : Equiv.Perm ι, N.PathFamily σ), N.signedFamilyWeight family
  exact (Fintype.sum_sigma'
    (fun σ (family : N.PathFamily σ) =>
      Equiv.Perm.sign σ • N.familyWeight family)).symm

/--
LGV cancellation form.

If the complement of `Good` has a sign-reversing involution, then the
determinant is the signed sum over the good path families only.  In the
classical theorem, `Good` will be the vertex-disjoint path families, and the
involution is the first-intersection tail swap.
-/
theorem det_matrix_eq_sum_goodFamilies_of_bad_involution [CommRing R]
    (N : FinitePathNetwork R ι) (Good : N.SignedPathFamily → Prop)
    [DecidablePred Good]
    (swap : {family : N.SignedPathFamily // ¬ Good family} →
      {family : N.SignedPathFamily // ¬ Good family})
    (hcancel : ∀ b, N.signedFamilyWeight b.1 +
      N.signedFamilyWeight (swap b).1 = 0)
    (hfixed : ∀ b, N.signedFamilyWeight b.1 ≠ 0 → swap b ≠ b)
    (hinvol : ∀ b, swap (swap b) = b) :
    Matrix.det N.matrix =
      ∑ family : {family : N.SignedPathFamily // Good family},
        N.signedFamilyWeight family.1 := by
  rw [det_matrix_eq_sum_signedPathFamilies]
  have hbad : (∑ family : {family : N.SignedPathFamily // ¬ Good family},
      N.signedFamilyWeight family.1) = 0 := by
    exact sum_eq_zero_of_sign_reversing_involution
      (fun family : {family : N.SignedPathFamily // ¬ Good family} =>
        N.signedFamilyWeight family.1)
      swap hcancel hfixed hinvol
  have hsplit := Fintype.sum_subtype_add_sum_subtype Good
    (fun family : N.SignedPathFamily => N.signedFamilyWeight family)
  rw [← hsplit, hbad, add_zero]

end FinitePathNetwork

end

end LGV
