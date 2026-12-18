/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarRootBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Polar Root Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.AngularSumBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedBranchInputs
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CheckedSqrtCandidate

open Real Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor
namespace PolarRootBounds

def H : Bounds := ⟨819.92961524511549,819.92961524511550⟩
def D : Bounds := ⟨244.11152392380615,244.11152392380616⟩
def s : Bounds := ⟨-0.27635266027315729,-0.27635266027315728⟩
def slope : Bounds := ⟨3.66882626577718709,3.66882626577718711⟩

def level : Bounds := (H.mul D).div (H.add D)
def radius : Bounds := dyadicSqrtCandidate level 112
def sqrtH : Bounds := dyadicSqrtCandidate H 112
def sqrtD : Bounds := dyadicSqrtCandidate D 112
def center : Bounds := D.div (H.add D)

theorem parameters_enclosed {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    H.Holds (5*anchorScaleCoefficient rho 1) ∧
    D.Holds (radialCoefficient rho rho 1) ∧
    s.Holds (contactSlope rho k) ∧ slope.Holds (cancellingSlope rho k) := by
  simpa [H,D,s,slope,Bounds.Holds, Set.mem_Icc, Rat.cast_ofScientific] using
    cancellation_inputs_enclosed hRoot hk

theorem geometric_constants_enclosed {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    level.Holds (contactLevel rho) ∧ radius.Holds √(contactLevel rho) ∧
    sqrtH.Holds √(5*anchorScaleCoefficient rho 1) ∧
    sqrtD.Holds √(radialCoefficient rho rho 1) ∧
    center.Holds (faceCenter rho) := by
  obtain ⟨hH,hD,_,_⟩ := parameters_enclosed hRoot hk
  have hA : level.Holds (contactLevel rho) :=
    Bounds.div_sound (Bounds.mul_sound hH hD) (Bounds.add_sound hH hD) (by decide +kernel)
  exact ⟨hA, Bounds.sqrt_sound hA (by decide +kernel),
    Bounds.sqrt_sound hH (by decide +kernel), Bounds.sqrt_sound hD (by decide +kernel),
    Bounds.div_sound hD (Bounds.add_sound hH hD) (by decide +kernel)⟩

def u : Bounds := dyadicSqrtCandidate (constantBounds (6/5)) 112
def qSmall : Bounds := ((constantBounds 3).sub ((constantBounds 2).mul u)).div (constantBounds 7)
def qLarge : Bounds := ((constantBounds 3).add ((constantBounds 2).mul u)).div (constantBounds 7)
def xSmall : Bounds := dyadicSqrtCandidate qSmall 112
def xLarge : Bounds := dyadicSqrtCandidate qLarge 112
def sinSmall : Bounds := dyadicSqrtCandidate ((constantBounds 1).sub qSmall) 112
def sinLarge : Bounds := dyadicSqrtCandidate ((constantBounds 1).sub qLarge) 112
def sqrt30 : Bounds := dyadicSqrtCandidate (constantBounds 30) 112
def wSmall : Bounds := ((constantBounds 18).add sqrt30).div (constantBounds 36)
def wLarge : Bounds := ((constantBounds 18).sub sqrt30).div (constantBounds 36)
def beta : Bounds := dyadicSqrtCandidate (constantBounds (1/3)) 112

theorem angular_nodes_enclosed :
    xSmall.Holds √smallNodeSquared ∧ xLarge.Holds √largeNodeSquared ∧
    sinSmall.Holds √(1-(√smallNodeSquared)^2) ∧ sinLarge.Holds √(1-(√largeNodeSquared)^2) ∧
    wSmall.Holds smallWeight ∧ wLarge.Holds largeWeight ∧ beta.Holds √(1/3:ℝ) := by
  have hSix : (constantBounds (6/5)).Holds (6/5 : ℝ) := by norm_num [constantBounds, Bounds.Holds]
  have hu : u.Holds √(6/5:ℝ) := Bounds.sqrt_sound hSix (by decide +kernel)
  have hTwo := Bounds.mul_sound (constantBounds_sound 2) hu
  have hSmall := Bounds.div_sound (Bounds.sub_sound (constantBounds_sound 3) hTwo)
    (constantBounds_sound 7) (by decide +kernel)
  have hLarge := Bounds.div_sound (Bounds.add_sound (constantBounds_sound 3) hTwo)
    (constantBounds_sound 7) (by decide +kernel)
  have hs : qSmall.Holds smallNodeSquared := by
    simpa [qSmall, smallNodeSquared] using hSmall
  have hl : qLarge.Holds largeNodeSquared := by
    simpa [qLarge, largeNodeSquared] using hLarge
  have hqs : 0 ≤ smallNodeSquared := (show (0:ℝ) ≤ qSmall.lo by norm_num
    [qSmall, u, Bounds.div, Bounds.mul, Bounds.sub, Bounds.inv, constantBounds,
      dyadicSqrtCandidate]).trans hs.1
  have hql : 0 ≤ largeNodeSquared := (show (0:ℝ) ≤ qLarge.lo by norm_num
    [qLarge, u, Bounds.div, Bounds.mul, Bounds.add, Bounds.inv, constantBounds,
      dyadicSqrtCandidate]).trans hl.1
  have hz : sqrt30.Holds √(30:ℝ) := by
    simpa using Bounds.sqrt_sound (constantBounds_sound 30) (J := sqrt30) (by decide +kernel)
  have hBeta : (constantBounds (1/3)).Holds (1/3 : ℝ) := by norm_num [constantBounds, Bounds.Holds]
  refine ⟨Bounds.sqrt_sound hs (by decide +kernel), Bounds.sqrt_sound hl (by decide +kernel),?_,?_,?_,?_,?_⟩
  · rw [Real.sq_sqrt hqs]
    have hSin : ((constantBounds 1).sub qSmall).Holds (1-smallNodeSquared) := by
      simpa only [Rat.cast_one] using (Bounds.sub_sound (constantBounds_sound 1) hs)
    exact Bounds.sqrt_sound hSin (by decide +kernel)
  · rw [Real.sq_sqrt hql]
    have hSin : ((constantBounds 1).sub qLarge).Holds (1-largeNodeSquared) := by
      simpa only [Rat.cast_one] using (Bounds.sub_sound (constantBounds_sound 1) hl)
    exact Bounds.sqrt_sound hSin (by decide +kernel)
  · simpa [smallWeight,wSmall] using Bounds.div_sound
      (Bounds.add_sound (constantBounds_sound 18) hz) (constantBounds_sound 36) (by decide +kernel)
  · simpa [largeWeight,wLarge] using Bounds.div_sound
      (Bounds.sub_sound (constantBounds_sound 18) hz) (constantBounds_sound 36) (by decide +kernel)
  · exact Bounds.sqrt_sound hBeta (by decide +kernel)


end PolarRootBounds
end NymanTaylor
