/- GID: D5/S3/LinearAlgebra/Matrix/ScalarSchurCriterion
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/ScalarSchurCriterion
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact criteria for a rational quadratic form in two variables to be nonnegative or positive, by the Schur complement and by the coefficients. -/

module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Criterion

/-! Sign criteria for the form `a x² + 2 b x y + c y²` with rational coefficients.

The theorems apply proofs from `Omega.LagrangeSchur` of OmegaMath. Coefficients and variables are
exact finite ratios, compared and ordered by value. `schurCorrection b c` is `b² / c`, so the
Schur complement of a nonzero `c` is `a - b² / c`.
-/

noncomputable section

@[expose] public section

namespace D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion

open Omega.LagrangeSchur (scalarForm schurCorrection)

/-- The form is nonnegative at all rational `x` and `y` exactly when either `c > 0` and
`a - b² / c ≥ 0`, or `c = 0`, `b = 0` and `a ≥ 0`. -/
theorem form_nonnegative_iff (a b c : Omega.FiniteRatio) :
    Omega.Iff
      (∀ x y : Omega.FiniteRatio,
        Omega.FiniteRatio.Le Omega.FiniteRatio.zero (scalarForm a b c x y))
      (Omega.Or
        (Omega.And (Omega.FiniteRatio.Lt Omega.FiniteRatio.zero c)
          (Omega.FiniteRatio.Le Omega.FiniteRatio.zero (a.sub (schurCorrection b c))))
        (Omega.And (c.Equivalent Omega.FiniteRatio.zero)
          (Omega.And (b.Equivalent Omega.FiniteRatio.zero)
            (Omega.FiniteRatio.Le Omega.FiniteRatio.zero a)))) :=
  Omega.LagrangeSchur.scalarForm_nonneg_iff a b c

/-- The form is positive at all rational `(x, y)` other than `(0, 0)` exactly when `c > 0` and
`a - b² / c > 0`. -/
theorem form_positive_iff (a b c : Omega.FiniteRatio) :
    Omega.Iff
      (∀ x y : Omega.FiniteRatio,
        Omega.Not (Omega.And (x.Equivalent Omega.FiniteRatio.zero)
          (y.Equivalent Omega.FiniteRatio.zero)) →
        Omega.FiniteRatio.Lt Omega.FiniteRatio.zero (scalarForm a b c x y))
      (Omega.And (Omega.FiniteRatio.Lt Omega.FiniteRatio.zero c)
        (Omega.FiniteRatio.Lt Omega.FiniteRatio.zero (a.sub (schurCorrection b c)))) :=
  Omega.LagrangeSchur.scalarForm_pos_iff a b c

/-- The form is nonnegative at all rational `x` and `y` exactly when `a ≥ 0`, `c ≥ 0` and
`b² ≤ a c`. -/
theorem form_nonnegative_iff_coefficients (a b c : Omega.FiniteRatio) :
    Omega.Iff
      (∀ x y : Omega.FiniteRatio,
        Omega.FiniteRatio.Le Omega.FiniteRatio.zero (scalarForm a b c x y))
      (Omega.And (Omega.FiniteRatio.Le Omega.FiniteRatio.zero a)
        (Omega.And (Omega.FiniteRatio.Le Omega.FiniteRatio.zero c)
          (Omega.FiniteRatio.Le b.square (a.mul c)))) :=
  Omega.LagrangeSchur.scalarForm_nonneg_iff_coefficients a b c

end D5.S3.LinearAlgebra.Matrix.ScalarSchurCriterion
