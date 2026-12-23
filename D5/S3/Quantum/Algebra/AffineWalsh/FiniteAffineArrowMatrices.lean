/- GID: D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineArrowMatrices
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/FiniteAffineArrowMatrices
   mirror-E: none(waiver:exact-finite-pair-arrow-action)
   anchors: []
   utility: none
   digest: Matrix units realize partial pair-arrow composition, with zero for mismatched endpoints. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import Mathlib.Data.Matrix.Basis

namespace D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices

open FiniteAffine

/-- The matrix unit at the arrow's target row and source column. -/
def arrowMatrix (f : Arrow) : CellMatrix := Matrix.single f.target f.source 1

/-- Matrix multiplication follows the existing partial composition, with zero for no composite. -/
theorem arrowMatrix_mul (g f : Arrow) :
    arrowMatrix g * arrowMatrix f =
      ((Arrow.comp g f).map arrowMatrix).getD 0 := by
  by_cases h : f.target = g.source
  · simp [arrowMatrix, Arrow.comp, h]
  · simp [arrowMatrix, Arrow.comp, h, Ne.symm h]

/-- There is one diagonal arrow per cell, with the same code in both six-bit fields. -/
theorem diagonal_arrow_geometry :
    Nat.card {f : Arrow // f.source = f.target} = 64 ∧
    ∀ x : Cell, (arrowCode (Arrow.id x)).val = 65 * (cellCode x).val := by
  let diagonal : {f : Arrow // f.source = f.target} ≃ Cell :=
    { toFun := fun f => f.val.source
      invFun := fun x => ⟨Arrow.id x, rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by cases h; rfl
      right_inv := fun _ => rfl }
  constructor
  · rw [Nat.card_congr (diagonal.trans cellCode), Nat.card_fin]
  · intro x
    change (cellCode x).val + 64 * (cellCode x).val = _
    omega

end D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineArrowMatrices
