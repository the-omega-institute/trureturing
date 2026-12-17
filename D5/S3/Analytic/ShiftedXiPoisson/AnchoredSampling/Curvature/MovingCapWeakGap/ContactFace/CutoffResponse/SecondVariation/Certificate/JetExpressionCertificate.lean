/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetExpressionCertificate
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Expression Certificate for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBoundsExpression
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.StationaryProfile

open MvPowerSeries

namespace NymanTaylor

inductive JetExpressionCertificate {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    TaylorExpression ι → JetBounds ι → Prop
  | constant {x : ℝ} {I : Bounds} (h : I.Holds x) :
      JetExpressionCertificate n (.const x) (.constant I)
  | coordinate (i : ι) :
      JetExpressionCertificate n (.coord i) (.coordinate i)
  | add {a b : TaylorExpression ι} {I J : JetBounds ι}
      (ha : JetExpressionCertificate n a I) (hb : JetExpressionCertificate n b J) :
      JetExpressionCertificate n (.add a b) (I.add J)
  | sub {a b : TaylorExpression ι} {I J : JetBounds ι}
      (ha : JetExpressionCertificate n a I) (hb : JetExpressionCertificate n b J) :
      JetExpressionCertificate n (.sub a b) (I.sub J)
  | mul {a b : TaylorExpression ι} {I J : JetBounds ι}
      (ha : JetExpressionCertificate n a I) (hb : JetExpressionCertificate n b J) :
      JetExpressionCertificate n (.mul a b) (I.mul J)
  | inv {a : TaylorExpression ι} {I : JetBounds ι}
      (ha : JetExpressionCertificate n a I) (h : (I 0).avoidsZero = true) :
      JetExpressionCertificate n (.inv a) (I.inverseSeries n)
  | sqrt {a : TaylorExpression ι} {I : JetBounds ι} {R : Bounds}
      (ha : JetExpressionCertificate n a I) (h : (I 0).avoidsZero = true)
      (hr : (I 0).sqrtCheck R = true) :
      JetExpressionCertificate n (.sqrt a) (I.squareRootSeries R n)

theorem JetExpressionCertificate.sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {e : TaylorExpression ι} {I : JetBounds ι}
    (h : JetExpressionCertificate n e I) (hn : 0 < n) :
    I.Encloses e.series n := by
  induction h with
  | constant h => exact JetBounds.constant_sound h n
  | coordinate i => exact JetBounds.coordinate_sound i n
  | add _ _ h₁ h₂ => exact JetBounds.add_sound h₁ h₂
  | sub _ _ h₁ h₂ => exact JetBounds.sub_sound h₁ h₂
  | mul _ _ h₁ h₂ => exact JetBounds.mul_sound h₁ h₂
  | inv _ hz h₁ => exact JetBounds.inverseSeries_sound h₁ hn hz
  | sqrt _ hz hr h₁ => exact JetBounds.squareRootSeries_sound h₁ hn hz hr


end NymanTaylor
