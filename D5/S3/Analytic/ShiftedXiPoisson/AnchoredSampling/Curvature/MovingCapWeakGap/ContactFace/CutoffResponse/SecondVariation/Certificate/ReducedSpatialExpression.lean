/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedSpatialExpression
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Spatial Expression for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.TaylorExpressionSubstitution
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ReducedRayEnergy
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.WindowProfile

open Finset Finsupp MvPowerSeries Real
namespace NymanTaylor
namespace WindowProfile
local instance {n : ℕ} : Add (WindowTaylor n 5) := ⟨fun x y => WindowTaylor.pack (x.unpack.add y.unpack 112)⟩
local instance {n : ℕ} : Mul (WindowTaylor n 5) := ⟨fun x y => WindowTaylor.pack (x.unpack.mul y.unpack 112)⟩

def spatialOnChart {n : ℕ} (rho k e v₁ v₂ : WindowTaylor n 5)
    (Y : Fin 7 → WindowTaylor n 5) :
    WindowTaylor n 5 × WindowTaylor n 5 × WindowTaylor n 5 :=
  let t := Y 0
  let w := k + Y 1
  let x := k + Y 2
  let y := k + Y 3
  let u := v₁ + Y 4
  let z := v₂ + Y 5
  let offset := Y 6
  rotatedData rho e t w x y (x+offset*u) (y+offset*z)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem spatialOnChart_expression {n : ℕ} {rho k : ℝ} {v : ℝ × ℝ}
    {R K E V₁ V₂ : Bounds}
    (hr : R.Holds rho) (hk : K.Holds k) (he : E.Holds (√(2:ℝ)/2))
    (hv₁ : V₁.Holds v.1) (hv₂ : V₂.Holds v.2)
    (Y : Fin 7 → WindowTaylor n 5) :
    let D := spatialOnChart (WindowTaylor.pack (.literal rho R hr))
      (WindowTaylor.pack (.literal k K hk)) (WindowTaylor.pack (.literal (√(2:ℝ)/2) E he))
      (WindowTaylor.pack (.literal v.1 V₁ hv₁)) (WindowTaylor.pack (.literal v.2 V₂ hv₂)) Y
    let Q := fun i => (Y i).expression
    let S := spatialExpression rho k v
    (D.1.expression, D.2.1.expression, D.2.2.expression) =
      (TaylorExpressionSubstitution.replace Q S.1,
        TaylorExpressionSubstitution.replace Q S.2.1,
        TaylorExpressionSubstitution.replace Q S.2.2) := rfl


end WindowProfile
end NymanTaylor
