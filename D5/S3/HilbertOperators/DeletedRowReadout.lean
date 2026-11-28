/- GID: D5/S3/HilbertOperators/DeletedRowReadout
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/DeletedRowReadout
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The deleted-row residual determines the derivative and Jacobian of a blind boundary readout. -/

import OmegaMath.Analysis.DeletedRowReadout

/-! The determinant coefficient of a two-angle eigenvector observation. -/

noncomputable section

namespace D5.S3.HilbertOperators.DeletedRowReadout

open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The boundary amplitude at a blind point has a positive inverse diagonal factor. -/
theorem hasFDerivAt_readout_with_positive_det_factor
    {z : ℂ} {A R : ℂ → E →L[ℂ] E} {u : ℂ → E} {v e : E}
    {a : ℂ → ℝ} {p : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ}
    (hA : ∀ᶠ x in 𝓝 z, (A x).toLinearMap.IsSymmetric)
    (hu : ∀ᶠ x in 𝓝 z, ‖u x‖ = 1) (he : inner ℂ e v = 0)
    (hAu : ∀ᶠ x in 𝓝 z, A x (u x) = (a x : ℂ) • u x)
    (hAv : ∀ᶠ x in 𝓝 z, A x v = p x • e)
    (hR : ∀ᶠ x in 𝓝 z, Function.LeftInverse (R x) (A x + rankOne ℂ (u x) (u x)))
    (huz : u z = v) (hne : e ≠ 0) (hcu : ContinuousAt u z) (hcR : ContinuousAt R z)
    (hp : HasFDerivAt p D z)
    (hRright : Function.RightInverse (R z) (A z + rankOne ℂ (u z) (u z)))
    (hpos : ∀ w ≠ 0, 0 < (inner ℂ ((A z + rankOne ℂ (u z) (u z)) w) w).re) :
    let G := (inner ℂ e (R z e)).re
    0 < G ∧ inner ℂ e (R z e) = (G : ℂ) ∧
      HasFDerivAt (fun x => inner ℂ e (u x)) (-G • D) z ∧
      |LinearMap.det (fderiv ℝ (fun x => inner ℂ e (u x)) z).toLinearMap| =
        G ^ 2 * |LinearMap.det D.toLinearMap| :=
  Omega.Analysis.DeletedRowReadout.hasFDerivAt_readout_with_positive_det_factor
    hA hu he hAu hAv hR huz hne hcu hcR hp hRright hpos

end D5.S3.HilbertOperators.DeletedRowReadout
