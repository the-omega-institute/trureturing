/- GID: D5/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/UnitDiagonalPairForm
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A symmetric rational reading that is one on the diagonal has nonnegative two-point forms exactly when its value lies between -1 and 1. -/

module
prelude
public import OmegaMath.Algebra.Heap.TwoPointForm

/-! Bounds on a symmetric reading of two points from its two-point form.

The theorems apply proofs from `Omega.FiniteRatio` of OmegaMath. The reading takes exact finite
ratios as values, which are compared and ordered by value. The form at the weights `c` and `d` is
`c² κ(x,x) + c d κ(x,y) + d c κ(y,x) + d² κ(y,y)`.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm

/-- If `κ(x,x) = κ(y,y) = 1` and `κ(x,y) = κ(y,x)`, the form at the weights `1` and `-1` is
nonnegative exactly when `κ(x,y) ≤ 1`. -/
theorem reading_le_one_iff {X : Type u} (κ : X → X → Omega.FiniteRatio) (x y : X)
    (hx : Omega.FiniteRatio.Equivalent (κ x x) Omega.FiniteRatio.one)
    (hy : Omega.FiniteRatio.Equivalent (κ y y) Omega.FiniteRatio.one)
    (symm : Omega.FiniteRatio.Equivalent (κ x y) (κ y x)) :
    Omega.Iff
      (Omega.FiniteRatio.Le Omega.FiniteRatio.zero
        (Omega.FiniteRatio.pairForm κ x y Omega.FiniteRatio.one Omega.FiniteRatio.one.neg))
      (Omega.FiniteRatio.Le (κ x y) Omega.FiniteRatio.one) :=
  Omega.FiniteRatio.kappa_le_one_iff κ x y hx hy symm

/-- If `κ(x,x) = κ(y,y) = 1` and `κ(x,y) = κ(y,x)`, the form is nonnegative at all rational weights
exactly when `-1 ≤ κ(x,y) ≤ 1`. -/
theorem form_nonnegative_iff {X : Type u} (κ : X → X → Omega.FiniteRatio) (x y : X)
    (hx : Omega.FiniteRatio.Equivalent (κ x x) Omega.FiniteRatio.one)
    (hy : Omega.FiniteRatio.Equivalent (κ y y) Omega.FiniteRatio.one)
    (symm : Omega.FiniteRatio.Equivalent (κ x y) (κ y x)) :
    Omega.Iff
      (∀ c d, Omega.FiniteRatio.Le Omega.FiniteRatio.zero (Omega.FiniteRatio.pairForm κ x y c d))
      (Omega.And (Omega.FiniteRatio.Le Omega.FiniteRatio.one.neg (κ x y))
        (Omega.FiniteRatio.Le (κ x y) Omega.FiniteRatio.one)) :=
  Omega.FiniteRatio.pairForm_nonneg_iff κ x y hx hy symm

end D5.S3.LinearAlgebra.Matrix.UnitDiagonalPairForm
