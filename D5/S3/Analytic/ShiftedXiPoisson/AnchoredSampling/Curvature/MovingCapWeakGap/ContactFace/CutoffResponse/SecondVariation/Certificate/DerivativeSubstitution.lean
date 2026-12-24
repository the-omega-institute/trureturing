/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/DerivativeSubstitution
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Derivative Substitution for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SpatialRayBounds
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial
namespace NymanTaylor

theorem pderiv_aeval_coordinate {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (Q : ι → MvPolynomial κ ℝ) (source : ι) (target : κ)
    (hQ : ∀ i, pderiv target (Q i) = Pi.single (M := fun _ => MvPolynomial κ ℝ) source 1 i)
    (p : MvPolynomial ι ℝ) :
    pderiv target (aeval Q p) = aeval Q (pderiv source p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, pderiv_mul, ih, pderiv_X, map_add, hQ]
    by_cases h : i = source <;> simp [h]


end NymanTaylor
