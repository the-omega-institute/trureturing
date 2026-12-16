/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoffChart
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoffChart
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform clipping loss and angular comparison in a single depth sublevel. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

open Filter Set
open scoped Topology ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSignedDensity
open Set Filter Topology
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.CenteredRate.ReferenceRates
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactBranchDisagreementVolume
open Set MeasureTheory Filter Real Topology
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactOptimizerInvariantLaw
open scoped symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference

open MovingCapWeakGap.ContactBranchActiveRateGeometry

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate

private theorem omitted_ray_radius_bound
    {f f' : ℝ → ℝ} {s r b c t J : ℝ} (hsr : s ≤ r) (hc : 0 < c) (hJ : 0 ≤ J)
    (hDeriv : ∀ x ∈ Icc s r, HasDerivAt f (f' x) x)
    (hLower : ∀ x ∈ Ioo s r, c ≤ f' x)
    (hFace : b - J * t^2 ≤ f s) (hBand : f r ≤ b) :
    r - s ≤ J * t^2 / c := by
  rcases lt_or_eq_of_le hsr with hlt | heq
  · have hCont : ContinuousOn f (Icc s r) := fun x hx =>
      (hDeriv x hx).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hSlope⟩ :=
      exists_hasDerivAt_eq_slope f f' hlt hCont
        (fun x hx => hDeriv x (Ioo_subset_Icc_self hx))
    have hAt := hLower x hx
    rw [hSlope] at hAt
    have hGap := (le_div_iff₀ (sub_pos.mpr hlt)).mp hAt
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    linarith only [hFace, hBand, hGap]
  · subst r
    rw [sub_self]
    positivity


private theorem ray_face_crossing_bounds
    {H D r0 R cap m t p ell J K c : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hcap : 0 < cap)
    (hTrans : r0 ≤ cap * √(H*D/(H+D))) (ht : 0 < t) (ht1 : t ≤ 1)
    (hTotal : 0 ≤ ell+J) (hc : 0 < c)
    {f f' : ℝ → ℝ} {r θ : ℝ} (hr : r ∈ Icc 0 R)
    (hSlope : ∀ s ∈ Icc r0 R, HasDerivAt f (f' s) s ∧ c ≤ f' s)
    (hFace : ∀ s ∈ Icc r0 R, s*(cos θ/√H - sin θ/√D) = cap →
      K*(s*cos θ/√H-m)^2 ≤ f s-p+J*t^2)
    (hKpos : 0 < K)
    (hOut : cap < r*(cos θ/√H - sin θ/√D)) (hb : f r < p + ell*t^2) :
    |r*cos θ/√H-m| ≤ (√((ell+J)/K) + (ell+J)/(c*√H))*t ∧
      r*(cos θ/√H - sin θ/√D)-cap ≤ ((ell+J)/c)*(1/√H+1/√D)*t^2 := by
  let n := cos θ/√H - sin θ/√D
  let s := cap/n
  obtain ⟨hN, hsGeo, hsr, hEq⟩ := polar_face_radius hH hD hcap hr.1 hOut
  have hHN := sqrt_pos.mpr hH
  have hDN := sqrt_pos.mpr hD
  have hs : s ∈ Icc r0 R := ⟨hTrans.trans hsGeo,hsr.le.trans hr.2⟩
  have hSeg : Icc s r ⊆ Icc r0 R := Icc_subset_Icc hs.1 hr.2
  have hAt := hFace s hs hEq
  have hAtLow : p-J*t^2 ≤ f s := by
    linarith only [hAt, mul_nonneg hKpos.le (sq_nonneg (s*cos θ/√H-m))]
  have hWidth : r-s ≤ (ell+J)*t^2/c := by
    apply omitted_ray_radius_bound hsr.le hc hTotal (fun x hx => (hSlope x (hSeg hx)).1)
      (fun x hx => (hSlope x (hSeg (Ioo_subset_Icc_self hx))).2) (b := p+ell*t^2)
    · linarith only [hAtLow, show (ell+J)*t^2=ell*t^2+J*t^2 by ring]
    · exact hb.le
  have hMono : f s ≤ f r := by
    obtain ⟨z,hz,hDerv⟩ := exists_hasDerivAt_eq_slope f f' hsr
      (fun x hx => ((hSlope x (hSeg hx)).1.continuousAt.continuousWithinAt))
      (fun x hx => (hSlope x (hSeg (Ioo_subset_Icc_self hx))).1)
    have hh := (hSlope z (hSeg (Ioo_subset_Icc_self hz))).2
    rw [hDerv] at hh
    have hGap := (le_div_iff₀ (sub_pos.mpr hsr)).mp hh
    exact sub_nonneg.mp ((mul_nonneg hc.le (sub_nonneg.mpr hsr.le)).trans hGap)
  have hNear : |s*cos θ/√H-m| ≤ √((ell+J)/K)*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (div_nonneg hTotal hKpos.le)]
    have h := (le_div_iff₀ hKpos).mpr (show (s*cos θ/√H-m)^2*K ≤ (ell+J)*t^2 by
      nlinarith only [hAt,hMono,hb])
    linear_combination h
  have hT2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hW : 0 ≤ (ell+J)/c := div_nonneg hTotal hc.le
  have hCos : |cos θ/√H| ≤ 1/√H := by
    rw [abs_div,abs_of_pos hHN]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) hHN.le
  constructor
  · calc
      _ = |(s*cos θ/√H-m) + (r-s)*(cos θ/√H)| := by
        congr 1
        ring
      _ ≤ |s*cos θ/√H-m| + |(r-s)*(cos θ/√H)| := abs_add_le _ _
      _ ≤ √((ell+J)/K)*t + ((ell+J)*t^2/c)*(1/√H) := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hsr.le)]
        exact add_le_add hNear (mul_le_mul hWidth hCos (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        rw [show √((ell+J)/K)*t + (ell+J)*t^2/c*(1/√H) =
          √((ell+J)/K)*t + ((ell+J)/(c*√H))*t^2 by ring]
        rw [add_mul]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hT2 (show 0 ≤ (ell+J)/(c*√H) by positivity))
  · have hNV : n ≤ 1/√H+1/√D := by
      dsimp [n]
      rw [sub_eq_add_neg,← neg_div]
      exact add_le_add
        (div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_cos_le_one _)) hHN.le)
        (div_le_div_of_nonneg_right ((neg_le_abs _).trans (abs_sin_le_one _)) hDN.le)
    change r*n-cap ≤ _
    rw [← hEq, ← sub_mul]
    calc
      _ ≤ ((ell+J)*t^2/c)*(1/√H+1/√D) :=
        mul_le_mul hWidth hNV hN.le (by positivity)
      _ = _ := by ring


private theorem volume_near_affine_face {m cap a b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (ℝ × ℝ))
      {q | |q.1-m| ≤ a ∧ cap ≤ q.1-q.2 ∧ q.1-q.2 ≤ cap+b} =
        ENNReal.ofReal (2*a*b) := by
  let S := {q : ℝ × ℝ | |q.1-m| ≤ a ∧ cap ≤ q.1-q.2 ∧ q.1-q.2 ≤ cap+b}
  have hAbs : Measurable (fun q : ℝ × ℝ => |q.1-m|) := by fun_prop
  have hS : MeasurableSet S := (measurableSet_le hAbs
    measurable_const).inter ((measurableSet_le measurable_const
    (measurable_fst.sub measurable_snd)).inter (measurableSet_le
    (measurable_fst.sub measurable_snd) measurable_const))
  change volume S = _
  rw [Measure.volume_eq_prod,Measure.prod_apply hS]
  have hSec (x : ℝ) : volume (Prod.mk x ⁻¹' S) =
      (Icc (m-a) (m+a)).indicator (fun _ => ENNReal.ofReal b) x := by
    by_cases hx : x ∈ Icc (m-a) (m+a)
    · have hx' : |x-m| ≤ a := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      have hEq : Prod.mk x ⁻¹' S = Icc (x-cap-b) (x-cap) := by
        ext y
        change (|x-m| ≤ a ∧ cap ≤ x-y ∧ x-y ≤ cap+b) ↔ _
        rw [mem_Icc]
        constructor
        · rintro ⟨_,h₁,h₂⟩
          exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
        · rintro ⟨h₁,h₂⟩
          exact ⟨hx',by linarith only [h₂],by linarith only [h₁]⟩
      rw [indicator_of_mem hx,hEq,Real.volume_Icc,show x-cap-(x-cap-b)=b by ring]
    · have hx' : ¬ |x-m| ≤ a := fun h => hx ⟨by linarith only [(abs_le.mp h).1],
        by linarith only [(abs_le.mp h).2]⟩
      have hEq : Prod.mk x ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun _ h => hx' h.1)
      rw [hEq,measure_empty,indicator_of_notMem hx]
  simp_rw [hSec]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    show m+a-(m-a) = 2*a by ring, ← ENNReal.ofReal_mul hb, mul_comm b]




private theorem single_cutoff_omitted_weight_bound
    {H D R r0 cap m t p ell J K c W b : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R) (hcap : 0 < cap)
    (hTrans : r0 ≤ cap * √(H*D/(H+D))) (ht : 0 < t) (ht1 : t ≤ 1)
    (hK : 0 < K) (hTotal : 0 ≤ ell+J) (hc : 0 < c) (hW : 0 ≤ W)
    (hb : b ≤ p+ell*t^2) (energy : (ℝ × ℝ) × ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    let samples := Icc (0:ℝ) 1
    let ν := (volume : Measure ℝ).restrict samples
    let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ R^2}
    let P (θ r : ℝ) := (r*cos θ/√H,r*sin θ/√D)
    let O := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ samples ∧ cap < q.1.1-q.1.2 ∧
      energy q < b}
    let A := √((ell+J)/K) + (ell+J)/(c*√H)
    let B := ((ell+J)/c)*(1/√H+1/√D)
    MeasurableSet O → (∀ q ∈ Disk, |w q| ≤ W) →
    (∀ θ ∈ Icc (-π) π, ∀ u ∈ samples, ∀ s ∈ Icc r0 R,
      ∃ v ≥ c, HasDerivAt (fun r => energy (P θ r,u)) v s) →
    (∀ θ ∈ Icc (-π) π, ∀ u ∈ samples, ∀ s ∈ Icc r0 R,
      s*(cos θ/√H-sin θ/√D) = cap →
      K*((P θ s).1-m)^2 ≤ energy (P θ s,u)-p+J*t^2) →
    |∫ q in O, w q.1 ∂(volume.prod ν)| ≤ 2*W*A*B*t^3 := by
  intro samples ν Disk P O A B hMeas hWeight hDeriv hFace
  let S := {q : ℝ × ℝ | |q.1-m| ≤ A*t ∧ cap ≤ q.1-q.2 ∧ q.1-q.2 ≤ cap+B*t^2}
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hVol : (volume : Measure (ℝ × ℝ)) S = ENNReal.ofReal (2*(A*t)*(B*t^2)) :=
    volume_near_affine_face (mul_nonneg hB (sq_nonneg _))
  have hIncl : O ⊆ S ×ˢ (univ : Set ℝ) := by
    rintro ⟨q,u⟩ ⟨hq,hu,hOut,hLevel⟩
    have hp : 0 < q.1-q.2 := hcap.trans hOut
    obtain ⟨r,θ,hr,hθ,hX,hY⟩ := polar_coordinates_of_affine_face hH hD hp rfl
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ (q.1-q.2)*√(H*D/(H+D))).trans hr
    have hPolar : P θ r = q := by
      apply Prod.ext
      · change r*cos θ/√H = q.1
        rw [←hX,mul_comm, mul_div_cancel_right₀ _ (sqrt_pos.mpr hH).ne']
      · change r*sin θ/√D = q.2
        rw [←hY,mul_comm, mul_div_cancel_right₀ _ (sqrt_pos.mpr hD).ne']
    have hQ : H*q.1^2 + D*q.2^2 = r^2 := by
      rw [←hPolar]
      dsimp [P]
      rw [div_pow,div_pow,sq_sqrt hH.le,sq_sqrt hD.le]
      field_simp
      rw [cos_sq_add_sin_sq,mul_one]
    have hrR : r ≤ R := le_of_sq_le_sq (hQ ▸ hq) hR
    have hDiff : r*(cos θ/√H - sin θ/√D) = q.1-q.2 := by
      rw [←hPolar]
      dsimp [P]
      ring
    let f (r : ℝ) := energy (P θ r,u)
    have hDer (s : ℝ) (hs : s ∈ Icc r0 R) :
        HasDerivAt f (deriv f s) s ∧ c ≤ deriv f s := by
      obtain ⟨v,hv,hvD⟩ := hDeriv θ hθ u hu s hs
      rw [show deriv f s = v from hvD.deriv]
      exact ⟨hvD,hv⟩
    have hBound := ray_face_crossing_bounds hH hD hcap hTrans ht ht1 hTotal hc
      ⟨hr0,hrR⟩ hDer (hFace θ hθ u hu) hK
      (by rwa [hDiff]) (show f r < p+ell*t^2 from by dsimp [f]; rw [hPolar]; exact hLevel.trans_le hb)
    refine ⟨⟨?_,hOut.le,?_⟩,trivial⟩
    · have hFirst : r*cos θ/√H = q.1 := congrArg Prod.fst hPolar
      rw [←hFirst]
      exact hBound.1
    · rw [hDiff] at hBound
      linarith only [hBound.2]
  have hν : ν univ = 1 := by simp [ν,samples]
  have hSize : (volume.prod ν) O ≤ ENNReal.ofReal (2*(A*t)*(B*t^2)) := by
    calc
      _ ≤ (volume.prod ν) (S ×ˢ (univ : Set ℝ)) := measure_mono hIncl
      _ = _ := by rw [Measure.prod_prod,hVol,hν,mul_one]
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSize
  have hSizeR : (volume.prod ν).real O ≤ 2*(A*t)*(B*t^2) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (show 0 ≤ 2*(A*t)*(B*t^2) by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hSize
  by_cases hInt : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => w q.1) O (volume.prod ν)
  · calc
      _ ≤ ∫ q in O, |w q.1| ∂(volume.prod ν) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in O, W ∂(volume.prod ν) :=
        setIntegral_mono_on hInt.abs (integrableOn_const hFin) hMeas (fun q hq => hWeight q.1 hq.1)
      _ = W*(volume.prod ν).real O := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ W*(2*(A*t)*(B*t^2)) := mul_le_mul_of_nonneg_left hSizeR hW
      _ = _ := by ring
  · rw [integral_undef hInt,abs_zero]
    positivity

private theorem branchDisagreementEvent_empty_of_nonpos {rho t w b : ℝ} {ref : ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t) (hb : b ≤ 0)
    (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hRef : euclideanSquare ref = 1) :
    branchDisagreementEvent rho w b ref t = ∅ := by
  have hLower : BddBelow (contactHessian rho (t,w) '' cappedUnitDirections) :=
    hessian_bddBelow hRoot hCap ht
  have hEmpty (inv : ℝ → ℝ) :
      branchGate t inv (contactSamples (contactHessian rho (t,w)) ref
        (contactInfimum rho (t,w)+b*t^2)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hSample : (restoredDepth t q.1, angleDirection ref (inv q.2)) ∈ cappedUnitDirections :=
      ⟨hq.2.1,angleDirection_unit hRef _⟩
    have hValue : contactInfimum rho (t,w) ≤
        contactHessian rho (t,w) (restoredDepth t q.1,angleDirection ref (inv q.2)) :=
      csInf_le hLower ⟨_,hSample,rfl⟩
    have hBound := hq.2.2
    change contactHessian rho (t,w) (restoredDepth t q.1,angleDirection ref (inv q.2)) <
      contactInfimum rho (t,w)+b*t^2 at hBound
    linarith only [hValue,hBound,mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg t)]
  simp [branchDisagreementEvent, hEmpty]

private theorem clipping_bound_with_slice_error
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    {uncut feasible : Set X} {actual angularError capError : ℝ}
    (hUncut : MeasurableSet uncut) (hFeas : MeasurableSet feasible)
    (hInt : IntegrableOn g uncut μ)
    (hSlice : |actual - ∫ x in uncut ∩ feasible, g x ∂μ| ≤ angularError)
    (hCap : |∫ x in uncut \ feasible, g x ∂μ| ≤ capError) :
    |actual - ∫ x in uncut, g x ∂μ| ≤ angularError + capError := by
  have h₁ : IntegrableOn g (uncut ∩ feasible) μ := hInt.mono_set inter_subset_left
  have h₂ : IntegrableOn g (uncut \ feasible) μ := hInt.mono_set sdiff_subset
  have hUnion : (uncut \ feasible) ∪ (uncut ∩ feasible) = uncut := by
    ext x
    constructor
    · rintro (h | h)
      exacts [h.1,h.1]
    · intro h
      by_cases hx : x ∈ feasible
      · exact Or.inr ⟨h,hx⟩
      · exact Or.inl ⟨h,hx⟩
  have hEq : (∫ x in uncut, g x ∂μ) =
      (∫ x in uncut ∩ feasible, g x ∂μ) + ∫ x in uncut \ feasible, g x ∂μ := by
    conv_lhs => rw [← hUnion]
    rw [setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂.2)
      (hUncut.inter hFeas) h₂ h₁,add_comm]
  rw [hEq,← sub_sub]
  exact (abs_sub _ _).trans (add_le_add hSlice hCap)


private theorem single_actual_cutoff_shifted_sublevel_comparison
    {rho t w d H D R M G J b₁ b₂ : ℝ} {x : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d) (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hG : 0 < G) (hJ : 0 ≤ J) (hb : b₁ ≤ b₂) (hb₀ : b₁ ≤ 0)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1) (hDen : 0 < 1 - t * w)
    (hx₀ : 0 < x.1) (hxSep : 0 < capSep rho (t, w, x))
    (hx : depths (t, x) ∈ depthTriangle 1)
    (hMargin : 4 * t^2 * d^2 * J ≤ G / 2) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    euclideanSquare dir = 1 →
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let E (b : ℝ) := branchDisagreementEvent rho w (d^2 * b) dir t
    let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
    let cap := (x.2 - x.1) / d
    let Ω := Disk ∩ {q | q.1 - q.2 ≤ cap}
    let sample (q : ℝ × ℝ) := d • q + x
    let energy (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, sample q) / d^2
    let g (q : ℝ × ℝ) := rotatedSeparation rho w (t, x, sample q)
    let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t, x, sample q) / d
    let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
    let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
    let W (q : ℝ × ℝ) := 4 * |c q| / U q
    let F (qu : (ℝ × ℝ) × ℝ) := energy qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
    let sublevel := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ qu.2 ∈ Icc 0 1 ∧ F qu < b₂}
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ContinuousOn F (Disk ×ˢ univ) → ContinuousOn W Disk →
    (∀ q β, (sample q, β) ∈ E b₂ → q ∈ Disk) →
    (∀ q ∈ Disk, ∀ u ∈ Icc 0 1, b₁ ≤ F (q,u)) →
    (∀ q ∈ Disk, 0 < (sample q).1 ∧ t * ((sample q).1 + (sample q).2) < 1 ∧
      0 < capSep rho (t, w, sample q) ∧ G / 2 ≤ g q ∧ W q ≤ M ∧ b₂ - energy q ≤ J) →
    |volume.real (E b₂) / (t * d^3) -
        (∫ z, sublevel.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤
      2 * (2 * d^2 * J * t^2 / G) * M * volume.real Ω := by

  intro dir hUnit hOpt E Disk cap Ω sample energy g c U κ W F sublevel ν hF hW hSupp hLow hData
  have hEmpty : E b₁ = ∅ :=
    branchDisagreementEvent_empty_of_nonpos hRoot ht (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hb₀) hCap hUnit
  have hSupport (b : ℝ) (hb' : b ∈ ({b₁,b₂} : Set ℝ)) (q : ℝ × ℝ) (β : ℝ)
      (hq : (sample q,β) ∈ E b) : q ∈ Disk := by
    simp only [mem_insert_iff, mem_singleton_iff] at hb'
    rcases hb' with rfl | rfl
    · rw [hEmpty] at hq
      exact hq.elim
    · exact hSupp q β hq
  have hCompare := cutoff_chart_compares_to_shifted_shell hRho hRoot ht hd hH hD hR hM hG hJ hb
    hCap hDen hx₀ hxSep hx hMargin hOpt hF hW hSupport hData
  let shell := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ b₁ ≤ F qu ∧ F qu < b₂}
  change |(volume.real (E b₂) - volume.real (E b₁))/(t*d^3) -
    (∫ z, shell.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤ _ at hCompare
  have hSamples : ∀ᵐ z : (ℝ × ℝ) × ℝ ∂volume.prod ν, z.2 ∈ Icc (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)).mpr
      (.of_forall fun _ => ae_restrict_mem measurableSet_Icc)
  have hInt : (∫ z, shell.indicator (fun q => W q.1) z ∂volume.prod ν) =
      ∫ z, sublevel.indicator (fun q => W q.1) z ∂volume.prod ν := by
    apply integral_congr_ae
    filter_upwards [hSamples] with z hz
    have hEq : z ∈ shell ↔ z ∈ sublevel := by
      constructor
      · rintro ⟨hΩ, _, hF⟩
        exact ⟨hΩ, hz, hF⟩
      · rintro ⟨hΩ, _, hF⟩
        exact ⟨hΩ, hLow z.1 hΩ.1 z.2 hz, hF⟩
    by_cases h : z ∈ shell
    · rw [indicator_of_mem h, indicator_of_mem (hEq.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hh => h (hEq.mpr hh))]
  rwa [hEmpty,measureReal_empty,sub_zero,hInt] at hCompare

private theorem actual_cutoff_compare_unclipped
    {rho t w d H D R M G J b₂ p L Jface c₀ slope m : ℝ} {x : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d) (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hG : 0 < G) (hJ : 0 ≤ J)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1) (hDen : 0 < 1 - t * w)
    (hx₀ : 0 < x.1) (hxSep : 0 < capSep rho (t, w, x))
    (hx : depths (t, x) ∈ depthTriangle 1)
    (hMargin : 4 * t^2 * d^2 * J ≤ G / 2)
    (ht₁ : t ≤ 1) (hc₀ : 0 < c₀) (hLface : 0 ≤ L+Jface) (hSlope : 0 < slope)
    (hUpper : b₂ ≤ p+L*t^2) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    euclideanSquare dir = 1 →
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let E (b : ℝ) := branchDisagreementEvent rho w (d^2 * b) dir t
    let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
    let cap := (x.2 - x.1) / d
    let Ω := Disk ∩ {q | q.1 - q.2 ≤ cap}
    let sample (q : ℝ × ℝ) := d • q + x
    let energy (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, sample q) / d^2
    let g (q : ℝ × ℝ) := rotatedSeparation rho w (t, x, sample q)
    let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t, x, sample q) / d
    let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
    let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
    let W (q : ℝ × ℝ) := 4 * |c q| / U q
    let F (qu : (ℝ × ℝ) × ℝ) := energy qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
    let sublevel := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Disk ∧ qu.2 ∈ Icc 0 1 ∧ F qu < b₂}
    let rmin := √(H*D/(H+D))/2
    let P (θ r : ℝ) := (r*cos θ/√H,r*sin θ/√D)
    let A := √((L+Jface)/c₀)+(L+Jface)/(slope*√H)
    let B := ((L+Jface)/slope)*(1/√H+1/√D)
    let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    ContinuousOn F (Disk ×ˢ univ) → ContinuousOn W Disk →
    (∀ q β, (sample q, β) ∈ E b₂ → q ∈ Disk) →
    (∀ q ∈ Disk, 0 < (sample q).1 ∧ t * ((sample q).1 + (sample q).2) < 1 ∧
      0 < capSep rho (t, w, sample q) ∧ G / 2 ≤ g q ∧ W q ≤ M ∧ b₂ - energy q ≤ J) →
    1/2 ≤ cap →
    (∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc 0 1, ∀ r ∈ Icc rmin R,
      ∃ v ≥ slope, HasDerivAt (fun s => F (P θ s,u)) v r) →
    (∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc 0 1, ∀ r ∈ Icc rmin R,
      r*(cos θ/√H-sin θ/√D) = cap →
      c₀*((P θ r).1-(m-x.1)/d)^2 ≤ F (P θ r,u)-p+Jface*t^2) →
    |∫ q in sublevel \ {q | q.1.1-q.1.2 ≤ cap}, W q.1 ∂(volume.prod ν)| ≤ 2*M*A*B*t^3 ∧
    |volume.real (E b₂) / (t * d^3) -
        (∫ z, sublevel.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤
      2 * (2 * d^2 * J * t^2 / G) * M * volume.real Ω + 2*M*A*B*t^3 := by
  intro dir hUnit hOpt E Disk cap Ω sample energy g c U κ W F Aset rmin P A B ν hF hW hSupp hData hc hDeriv hFace
  let samples := Icc (0:ℝ) 1
  let feasible := {q : (ℝ × ℝ) × ℝ | q.1.1-q.1.2 ≤ cap}
  have hDiskC : IsCompact Disk := by
    have hClosed : IsClosed Disk := isClosed_le (by fun_prop) continuous_const
    exact (isCompact_closedBall (0 : ℝ × ℝ) _).of_isClosed_subset hClosed
      (fun q hq => by simpa only [Metric.mem_closedBall,dist_zero_right] using disk_norm_bound hH hD hR hq)
  have hBoxC : IsCompact (Disk ×ˢ samples) := hDiskC.prod isCompact_Icc
  have hFc : ContinuousOn F (Disk ×ˢ samples) := hF.mono (prod_mono Subset.rfl (subset_univ _))
  have hMeas : MeasurableSet Aset := by
    let Fext := (Disk ×ˢ samples).piecewise F (fun _ => 0)
    have hFm : Measurable Fext :=
      hFc.measurable_piecewise continuous_const.continuousOn hBoxC.measurableSet
    have hRel : Aset = (Disk ×ˢ samples) ∩ Fext ⁻¹' Iio b₂ := by
      ext q
      change (q.1 ∈ Disk ∧ q.2 ∈ samples ∧ F q < b₂) ↔
        (q.1 ∈ Disk ∧ q.2 ∈ samples) ∧ Fext q < b₂
      constructor
      · rintro ⟨h₁,h₂,h₃⟩
        exact ⟨⟨h₁,h₂⟩,by rwa [show Fext q = F q from piecewise_eq_of_mem _ _ _ ⟨h₁,h₂⟩]⟩
      · rintro ⟨⟨h₁,h₂⟩,h₃⟩
        rw [show Fext q = F q from piecewise_eq_of_mem _ _ _ ⟨h₁,h₂⟩] at h₃
        exact ⟨h₁,h₂,h₃⟩
    rw [hRel]
    exact hBoxC.measurableSet.inter (hFm measurableSet_Iio)
  have hFeas : MeasurableSet feasible :=
    measurableSet_le (measurable_fst.fst.sub measurable_fst.snd) measurable_const
  have hNonempty : (Disk ×ˢ samples).Nonempty := ⟨(0,0),by
    refine ⟨?_,⟨le_rfl,zero_le_one⟩⟩
    change H*0^2+D*0^2 ≤ R^2
    simpa using sq_nonneg R⟩
  obtain ⟨z,hz,hMin⟩ := hBoxC.exists_isMinOn hNonempty hFc
  let b₁ := min (min 0 b₂) (F z)
  have hb₁ : b₁ ≤ b₂ := (min_le_left ..).trans (min_le_right ..)
  have hb₀ : b₁ ≤ 0 := (min_le_left ..).trans (min_le_left ..)
  have hLow (q : ℝ × ℝ) (hq : q ∈ Disk) (u : ℝ) (hu : u ∈ samples) : b₁ ≤ F (q,u) :=
    (min_le_right ..).trans (hMin ⟨hq,hu⟩)
  have hActual := single_actual_cutoff_shifted_sublevel_comparison hRho hRoot ht hd hH hD hR hM hG hJ hb₁ hb₀
    hCap hDen hx₀ hxSep hx hMargin hUnit hOpt hF hW hSupp hLow hData
  let clipped := {qu : (ℝ × ℝ) × ℝ | qu.1 ∈ Ω ∧ qu.2 ∈ samples ∧ F qu < b₂}
  change |volume.real (E b₂)/(t*d^3) -
    (∫ z, clipped.indicator (fun q => W q.1) z ∂volume.prod ν)| ≤ _ at hActual
  have hClip : clipped = Aset ∩ feasible := by
    ext q
    simp only [clipped, Aset, feasible, Ω, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [hClip, integral_indicator (hMeas.inter hFeas)] at hActual
  have hOutside : MeasurableSet (Aset \ feasible) := hMeas.diff hFeas
  have hEqOut : Aset \ feasible =
      {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ samples ∧ cap < q.1.1-q.1.2 ∧ F q < b₂} := by
    ext q
    simp only [Aset, feasible, Set.mem_sdiff, mem_ofPred_eq, not_le]
    tauto
  rw [hEqOut] at hOutside
  have hRmin : rmin ≤ cap*√(H*D/(H+D)) := by
    unfold rmin
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right hc (sqrt_nonneg (H*D/(H+D)))
  have hOutsideBound := single_cutoff_omitted_weight_bound hH hD hR
    ((by norm_num : (0:ℝ)<1/2).trans_le hc) hRmin ht ht₁ hc₀ hLface hSlope hM hUpper F W hOutside
    (fun q hq => by
      rw [abs_of_nonneg (show 0 ≤ W q by dsimp [W]; positivity)]
      exact (hData q hq).2.2.2.2.1)
    hDeriv hFace
  rw [←hEqOut] at hOutsideBound
  have hInt : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => W q.1) Aset (volume.prod ν) :=
    (hW.comp continuous_fst.continuousOn (fun _ hq => hq.1)).integrableOn_compact hBoxC |>.mono_set
      (fun _ hq => ⟨hq.1,hq.2.1⟩)
  refine ⟨hOutsideBound,?_⟩
  rw [integral_indicator hMeas]
  exact clipping_bound_with_slice_error hMeas hFeas hInt hActual hOutsideBound

theorem actual_cutoff_clipping_on_filter
    {I : Type*} {F : Filter I} [F.IsCountablyGenerated]
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {t w d e b₂ m : I → ℝ} {x : I → ℝ × ℝ}
    {L A c₀ : ℝ} (hL : 0 ≤ L) (_hA : 0 ≤ A) (hc₀ : 0 < c₀)
    {K : ℝ} (hK : 0 ≤ K) (he : Tendsto e F (𝓝 0))
    (hNear : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |w i - k| ≤ K * e i ∧ ‖x i - (k, k)‖ ≤ K * e i ∧ movingGradient rho ((t i, w i), x i) = 0)
    (hX : ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      (depths (t i, x i), dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t i, w i) (depths (t i, x i), dir) = contactInfimum rho (t i, w i)) :
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H * D / (H + D)
    (∀ᶠ i in F, 1 / 2 ≤ ((x i).2 - (x i).1) / d i) →
    (∀ᶠ i in F, |b₂ i - a| ≤ A * e i ∧
      b₂ i - normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i)) / (d i)^2 ≤ L * (t i)^2) →
    (∀ B : ℝ, ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1 - q.2 = ((x i).2 - (x i).1) / d i →
      c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q) -
          normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i))) / (d i)^2) →
    ∃ R > 0, ∃ C ≥ 0, ∃ J ≥ 0, ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      let V := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b₂ i) dir (t i))
      let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
      let sample (q : ℝ × ℝ) := x i + d i • q
      let E (q : ℝ × ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, sample q) / (d i)^2
      let g (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i, x i, sample q)
      let c (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i, x i, sample q) / d i
      let U (q : ℝ × ℝ) := √((g q)^2 + 4 * (t i)^4 * (d i)^2 * (c q)^2)
      let W (q : ℝ × ℝ) := 4 * |c q| / U q
      let φ (z : (ℝ × ℝ) × ℝ) := E z.1 - (t i)^2 * (2*(c z.1)^2/(U z.1+g z.1)) * (1-z.2^2)
      let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
      let uncut := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ φ q < b₂ i}
      |∫ q in uncut \ {q | q.1.1-q.1.2 ≤ ((x i).2-(x i).1)/d i}, W q.1 ∂(volume.prod ν)| ≤ C*(t i)^3 ∧
      |V / (t i * (d i)^3) - ∫ q, uncut.indicator (fun q => W q.1) q ∂volume.prod ν| ≤
        C * (t i)^3 + J * (d i)^2 * (t i)^2 := by
  intro H D a hcap hBand hGrowth
  let G := jointSeparation rho (0, k, k)
  have hLevels (b : I → ℝ) (hb : ∀ᶠ i in F, |b i - a| ≤ A * e i) : Tendsto b F (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g := fun i => A * e i) (.of_forall fun _ => norm_nonneg _)
    · exact hb.mono fun _ h => by simpa only [Real.norm_eq_abs] using h
    · simpa only [mul_zero] using he.const_mul A
  have hb₂ := hLevels b₂ (hBand.mono fun _ h => h.1)
  obtain ⟨hRho, _, _, hD, hk₀, _⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_, _, hG, _⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G, movingCap] using hG
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : Tendsto t F (𝓝 0) := squeeze_zero' (hNear.mono fun _ h => h.1.le)
    (hNear.mono fun _ h => h.2.2.1) he
  have hd : Tendsto d F (𝓝 0) := squeeze_zero' (hNear.mono fun _ h => h.2.1.le)
    (hNear.mono fun _ h => h.2.2.2.1) he
  have hw : Tendsto w F (𝓝 k) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g := fun i => K * e i) (.of_forall fun _ => norm_nonneg _)
    · exact hNear.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.2.2.2.2.1
    · simpa only [mul_zero] using he.const_mul K
  have hPosB (b : I → ℝ) (hb : Tendsto b F (𝓝 a)) :
      ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ b i ∈ Ioc 0 (a + 1) := by
    filter_upwards [hNear, hb.eventually (Ioo_mem_nhds ha (by linarith : a < a + 1))] with i h hb
    exact ⟨h.1, h.2.1, hb.1, hb.2.le⟩
  obtain ⟨R₀, hR₀, hSupp₂⟩ := fixed_cutoff_depth_support hRoot hk (by positivity : 0 < a + 1)
    ht hw hd (hPosB b₂ hb₂) hX
  let R := √((H + D) * R₀^2) + √a + 1
  have hR : √a < R := by dsimp [R]; linarith only [sqrt_nonneg ((H + D) * R₀^2)]
  have hR₀' : 0 ≤ R := (sqrt_nonneg a).trans hR.le
  let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
  let B := 1 + R + max ((R + 1) / √H) ((R + 1) / √D)
  have hBQ : 0 ≤ max ((R + 1) / √H) ((R + 1) / √D) := by positivity
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith only [hR₀', hBQ]
  have hB : 0 ≤ B := zero_le_one.trans hB₁
  have hBR : R ≤ B := by dsimp [B]; linarith only [hBQ]
  have hBigger : max ((R + 1) / √H) ((R + 1) / √D) ≤ B := by dsimp [B]; linarith only [hR₀']
  have hDiskBound (q : ℝ × ℝ) (hq : q ∈ Disk) : ‖q‖ ≤ B := by
    have h := disk_norm_bound hH hD hR₀' hq
    exact h.trans ((max_le_max (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg H))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg D))).trans hBigger)
  have hUnitBound (v : ℝ × ℝ) (hv : H * v.1^2 + D * v.2^2 = 1) : ‖v‖ ≤ B := by
    have h := disk_norm_bound (p := v) hH hD zero_le_one (R := 1) (by rw [hv, one_pow])
    exact h.trans ((max_le_max (div_le_div_of_nonneg_right (le_add_of_nonneg_left hR₀') (sqrt_nonneg H))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hR₀') (sqrt_nonneg D))).trans hBigger)
  have hCover (p : ℝ × ℝ) (hp : ‖p‖ ≤ R₀) : p ∈ Disk := by
    have hp₁ : |p.1| ≤ R₀ := (by simpa only [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp₂ : |p.2| ≤ R₀ := (by simpa only [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    have h1 := sq_le_sq.mpr (hp₁.trans (le_abs_self R₀))
    have h2 := sq_le_sq.mpr (hp₂.trans (le_abs_self R₀))
    change H * p.1^2 + D * p.2^2 ≤ R^2
    calc
      _ ≤ (H + D) * R₀^2 := (add_le_add (mul_le_mul_of_nonneg_left h1 hH.le)
        (mul_le_mul_of_nonneg_left h2 hD.le)).trans_eq (by ring)
      _ = (√((H + D) * R₀^2))^2 := (sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (by dsimp [R]; linarith only [sqrt_nonneg a]) 2
  let sample (i : I) (q : ℝ × ℝ) := x i + d i • q
  let E (i : I) (q : ℝ × ℝ) :=
    normalizedReferenceExcess rho (w i) (t i, x i, sample i q) / (d i)^2
  let c (i : I) (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i, x i, sample i q) / d i
  let g (i : I) (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i, x i, sample i q)
  let U (i : I) (q : ℝ × ℝ) := √((g i q)^2 + 4 * (t i)^4 * (d i)^2 * (c i q)^2)
  let κ (i : I) (q : ℝ × ℝ) := 2 * (c i q)^2 / (U i q + g i q)
  let W (i : I) (q : ℝ × ℝ) := 4 * |c i q| / U i q
  let φ (i : I) (z : (ℝ × ℝ) × ℝ) := E i z.1 - (t i)^2 * κ i z.1 * (1 - z.2^2)
  let cap (i : I) := ((x i).2 - (x i).1) / d i
  let dir (i : I) := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
  let V (i : I) := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b₂ i) (dir i) (t i))
  let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let uncut (i : I) := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ φ i q < b₂ i}
  let uVec (θ : ℝ) := (cos θ / √H, sin θ / √D)
  obtain ⟨C, M, δ, hC, hM, hδ, hRad⟩ := actual_radial_cutoff_energy_rate hRoot hk hB hK
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hDepth⟩ := stationary_depth_chart_rates hRoot hk hB hK
  have hChart := cutoff_chart_near_base hRho hk₀ hG hK hB hDiskBound he
    (hNear.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  have hNearAll : ∀ᶠ i in F, ∀ q ∈ Disk ∪ {0}, 0 < (sample i q).1 ∧
      t i*((sample i q).1+(sample i q).2) < 1 ∧ 0 < capSep rho (t i,w i,sample i q) :=
    hChart.mono fun _ h => h.1
  have hCont : ∀ᶠ i in F, ContinuousOn (φ i) (Disk ×ˢ univ) ∧ ContinuousOn (W i) Disk :=
    hChart.mono fun _ h => h.2
  let J := a + 1 + C₀
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hMargin : ∀ᶠ i in F, 4 * (t i)^2 * (d i)^2 * J ≤ G / 2 := by
    have hh : Tendsto (fun i => 4 * (t i)^2 * (d i)^2 * J) F (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_mul] using
        (((ht.pow 2).const_mul 4).mul (hd.pow 2)).mul_const J
    exact hh.eventually (Iic_mem_nhds (half_pos hG))
  let r₀ := √a
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  let Cmix := |2 * D * k| * B + C₀
  let Jface := 2 * Cmix^2 / (G / 2)
  have hJface : 0 ≤ Jface := by dsimp [Jface]; positivity
  let Cclip := 2*M*(√((L+Jface)/c₀)+(L+Jface)/((r₀/2)*√H))*
    (((L+Jface)/(r₀/2))*(1/√H+1/√D))
  have hCclip : 0 ≤ Cclip := by dsimp [Cclip]; positivity
  let DiskBound := Metric.closedBall (0 : ℝ × ℝ) B
  have hDiskSub : Disk ⊆ DiskBound := by
    intro q hq
    simpa only [DiskBound,Metric.mem_closedBall,dist_zero_right] using hDiskBound q hq
  have hDiskFin : (volume : Measure (ℝ × ℝ)) DiskBound ≠ ⊤ :=
    (isCompact_closedBall (0 : ℝ × ℝ) B).measure_lt_top.ne
  let Cslice := (4*J/G)*M*volume.real DiskBound
  have hCslice : 0 ≤ Cslice := by dsimp [Cslice]; positivity
  refine ⟨R,hr₀.trans hR,Cclip,hCclip,Cslice,hCslice,?_⟩
  have hEventuallySlope : ∀ᶠ i in F, C*e i ≤ r₀/2 := by
    have hh : Tendsto (fun i => C*e i) F (𝓝 0) := by simpa using he.const_mul C
    exact hh.eventually (Iic_mem_nhds (half_pos hr₀))
  filter_upwards [hNear, hX, hNearAll, hCont, hSupp₂, hMargin, hPosB b₂ hb₂, hcap, hGrowth B,
    hBand, hEventuallySlope,
    he.eventually (Iio_mem_nhds (lt_min hδ (lt_min hδ₀ zero_lt_one))),
    (ht.prodMk_nhds hw).eventually (capAt_admissible hRho)] with
    i hNear hX hNearS hCont hs₂ hMargin hbBound hCapLo hGrowth hiBand hSlopeSmall hSmall hCap
  obtain ⟨ht, hd, hte, hde, hw, hx, hg⟩ := hNear
  have hSmall' : e i < min δ (min δ₀ 1) := hSmall
  have hδe := hSmall'.trans_le (min_le_left ..)
  have hδ₀e := hSmall'.trans_le ((min_le_right ..).trans (min_le_left ..))
  have he₁ := hSmall'.le.trans ((min_le_right ..).trans (min_le_right ..))
  have hxGeo : 0 < (x i).1 ∧ t i * ((x i).1 + (x i).2) < 1 ∧ 0 < capSep rho (t i, w i, x i) := by
    simpa [sample] using hNearS 0 (Or.inr rfl)
  have hSupport (q : ℝ × ℝ) (β : ℝ)
      (hq : (d i • q + x i, β) ∈ branchDisagreementEvent rho (w i) ((d i)^2 * b₂ i) (dir i) (t i)) :
      q ∈ Disk := hCover q (hs₂ q β hq).le
  have hBounds (q : ℝ × ℝ) (hq : q ∈ Disk) :
      0 < (sample i q).1 ∧ t i * ((sample i q).1 + (sample i q).2) < 1 ∧
        0 < capSep rho (t i, w i, sample i q) ∧ G / 2 ≤ g i q ∧ W i q ≤ M ∧ b₂ i - E i q ≤ J := by
    have hGeo' := hNearS q (Or.inl hq)
    have hRates := hRad ht hd hte hde hδe hw hx (hDiskBound q hq) hg 1 ⟨zero_le_one, hB₁⟩
      0 ⟨le_rfl, zero_le_one⟩
    dsimp only at hRates
    simp only [mul_one] at hRates
    have hE := (hDepth ht hd hte hde hδ₀e hw hx (hDiskBound q hq) hg).1
    have hE' : -(C₀ * e i) ≤ E i q := by
      have hS := (abs_le.mp hE).1
      change - (C₀ * e i) ≤ normalizedReferenceExcess rho (w i) (t i, x i, d i • q + x i) / (d i)^2-
        (H * q.1^2 + D * q.2^2) at hS
      have hQ : 0 ≤ H * q.1^2 + D * q.2^2 := by positivity
      dsimp [E, sample]
      rw [add_comm (x i)]
      linarith only [hS, hQ]
    have hBound : b₂ i - E i q ≤ J := by
      dsimp [J]
      linarith only [hbBound.2.2.2, hE', mul_le_of_le_one_right hC₀ he₁]
    exact ⟨hGeo'.1, hGeo'.2.1, hGeo'.2.2, hRates.2.2.2.2.2, hRates.2.2.2.1, hBound⟩
  let polar (z : ℝ × ℝ) (r : ℝ) := ((r*cos z.1/√H,r*sin z.1/√D),z.2)
  have hPolarEq (z : ℝ × ℝ) (r : ℝ) : (polar z r).1 = r • uVec z.1 := by
    apply Prod.ext <;> dsimp [polar,uVec] <;> ring
  have hMap (z : ℝ × ℝ) : MapsTo (fun r => (polar z r).1) (Icc 0 R) Disk := by
    intro r hr
    change (polar z r).1 ∈ Disk
    rw [hPolarEq]
    let v := uVec z.1
    change H*(r*v.1)^2+D*(r*v.2)^2 ≤ R^2
    rw [show H*(r*v.1)^2+D*(r*v.2)^2 = r^2*(H*v.1^2+D*v.2^2) by ring,
      ellipse_unit z.1 hH hD,mul_one]
    exact pow_le_pow_left₀ hr.1 hr.2 2
  have hRadial (θ : ℝ) (hθ : θ ∈ Icc (-π) π) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
      (r : ℝ) (hr : r ∈ Icc (r₀/2) R) : ∃ v ≥ r₀/2,
      HasDerivAt (fun s => φ i (polar (θ,u) s)) v r := by
    let z := (θ,u)
    let v := uVec z.1
    have hQ : H*v.1^2+D*v.2^2=1 := ellipse_unit z.1 hH hD
    have hR' := hRad ht hd hte hde hδe hw hx (hUnitBound v hQ) hg r
      ⟨(half_pos hr₀).le.trans hr.1,hr.2.trans hBR⟩ u hu
    dsimp only at hR'
    rw [hQ,mul_one,mul_one] at hR'
    have hSample (r : ℝ) : sample i (polar z r).1 = x i + (d i * r) • v := by
      rw [hPolarEq]
      simp [sample,smul_smul,v]
    have hValue (r : ℝ) : φ i (polar z r) =
        normalizedReferenceExcess rho (w i) (t i, x i, x i + (d i * r) • v) / (d i)^2 -
          (t i)^2 * (2 * (capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i)^2/
            (√((capRotationSeparation rho (t i, w i, x i, x i + (d i * r) • v))^2+
              4 * (t i)^4 * (d i)^2 * (capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i)^2)+
                capRotationSeparation rho (t i, w i, x i, x i + (d i * r) • v))) * (1 - z.2^2) := by
      dsimp only [φ, E, κ, U, c, g]
      rw [hSample]
      rfl
    obtain ⟨_,⟨df,hdf,hdfBound⟩,_⟩ := hR'
    have hScale := (abs_le.mp hdfBound).1
    exact ⟨df,by linarith only [hScale,hr.1,hSlopeSmall],
      hdf.congr_of_eventuallyEq (.of_forall hValue)⟩
  have hCoerce (θ : ℝ) (_ : θ ∈ Icc (-π) π) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
      (s : ℝ) (hs : s ∈ Icc (r₀/2) R)
      (hCross : s*(cos θ/√H-sin θ/√D) = cap i) :
      c₀ * ((polar (θ,u) s).1.1 - (m i - (x i).1)/d i)^2 ≤
        φ i (polar (θ,u) s) - normalizedReferenceExcess rho (w i) (t i,x i,(m i,m i))/(d i)^2
          + Jface*(t i)^2 := by
    let z := (θ,u)
    let q := (polar z s).1
    have hqs : q ∈ Disk := hMap z (show s ∈ Icc 0 R from ⟨(half_pos hr₀).le.trans hs.1, hs.2⟩)
    have hqB := hDiskBound q hqs
    have hEq : q.1 - q.2 = cap i := by
      change s * cos z.1 / √H - s * sin z.1 / √D = _
      change _ = ((x i).2 - (x i).1) / d i
      change s*(cos θ/√H-sin θ/√D) = ((x i).2 - (x i).1)/d i at hCross
      rw [← hCross]
      change s * cos z.1 / √H - s * sin z.1 / √D = s * (cos z.1 / √H - sin z.1 / √D)
      ring
    have hCoerce := hGrowth q hqB hEq
    have hTable := hDepth ht hd hte hde hδ₀e hw hx hqB hg
    have hMixed : |c i q| ≤ Cmix := by
      have hMixed' : |c i q - 2 * D * k * q.2| ≤ C₀ * e i := by
        simpa only [c, sample, add_comm (x i)] using hTable.2.1
      have hq₂ : |q.2| ≤ B := (by simpa only [Real.norm_eq_abs] using norm_snd_le q : |q.2| ≤ ‖q‖).trans hqB
      calc
        _ ≤ |c i q - 2 * D * k * q.2| + |2 * D * k * q.2| := by
          simpa only [sub_add_cancel] using abs_add_le (c i q - 2 * D * k * q.2) (2 * D * k * q.2)
        _ ≤ C₀ * 1 + |2 * D * k| * B := add_le_add
          (hMixed'.trans (mul_le_mul_of_nonneg_left he₁ hC₀))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq₂ (abs_nonneg _))
        _ = Cmix := by dsimp [Cmix]; ring
    have hSep : G / 2 ≤ g i q := by
      have h := hRad ht hd hte hde hδe hw hx hqB hg 1 ⟨zero_le_one, hB₁⟩
        0 ⟨le_rfl, zero_le_one⟩
      simpa only [g, sample, capRotationSeparation, mul_one] using h.2.2.2.2.2
    have hκ : κ i q ≤ Jface := by
      have hU : 0 ≤ U i q := sqrt_nonneg _
      have hG' : 0 < G / 2 := half_pos hG
      change 2 * (c i q)^2 / (U i q + g i q) ≤ 2 * Cmix^2 / (G / 2)
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hMixed.trans (le_abs_self Cmix))) (by norm_num))
        hG' (by linarith only [hU, hSep])
    have hFactor : 0 ≤ 1 - z.2^2 := by nlinarith only [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    have hOffset : κ i q * (1 - z.2^2) ≤ Jface := by
      calc
        _ ≤ Jface * (1 - z.2^2) := mul_le_mul_of_nonneg_right hκ hFactor
        _ ≤ Jface := by nlinarith only [mul_nonneg hJface (sq_nonneg z.2)]
    have hOffset' := mul_le_mul_of_nonneg_left hOffset (sq_nonneg (t i))
    have hTarget : q.1 - (m i - (x i).1)/d i = ((x i).1 + d i*q.1 - m i)/d i := by
      field_simp [hd.ne']
      ring
    change c₀ * (q.1 - (m i-(x i).1)/d i)^2 ≤
      φ i (polar z s) - normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i)) / (d i)^2 +
        Jface * (t i)^2
    rw [hTarget]
    rw [sub_div (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q))] at hCoerce
    change _ ≤ E i q - _ at hCoerce
    dsimp only [φ]
    change _ ≤ E i q - (t i)^2 * κ i q * (1 - z.2^2) - _ + _
    linarith only [hCoerce, hOffset',
      show (t i)^2 * (κ i q * (1 - z.2^2)) = (t i)^2 * κ i q * (1 - z.2^2) by ring,
      show (t i)^2 * Jface = Jface * (t i)^2 by ring]
  have hCompare := actual_cutoff_compare_unclipped (m := m i) hRho hRoot ht hd hH hD hR₀'
    hM hG hJ hCap.1 hCap.2 hxGeo.1 hxGeo.2.2 hX.1.1 hMargin (hte.trans he₁) hc₀
    (add_nonneg hL hJface) (half_pos hr₀) (sub_le_iff_le_add.mp hiBand.2 |>.trans_eq (add_comm ..))
    hX.1.2 hX.2
  dsimp only at hCompare
  have hRaw := hCompare
    (by simpa only [φ,E,κ,U,g,c,sample,add_comm (x i),mul_pow,mul_assoc] using hCont.1)
    (by simpa only [W,U,g,c,sample,add_comm (x i),mul_pow,mul_assoc] using hCont.2)
    hSupport
    (by intro q hq; simpa only [sample,add_comm (x i),g,W,U,c,E,mul_pow,mul_assoc] using hBounds q hq)
    hCapLo
    (by intro θ hθ u hu r hr
        simpa only [polar,φ,E,κ,U,g,c,sample,add_comm (x i),mul_pow,mul_assoc] using
          (hRadial θ hθ u hu r hr))
    (by intro θ hθ u hu r hr hh
        simpa only [polar,φ,E,κ,U,g,c,sample,add_comm (x i),mul_pow,mul_assoc] using
          (hCoerce θ hθ u hu r hr hh))
  have hArea : volume.real (Disk ∩ {q : ℝ × ℝ | q.1-q.2 ≤ cap i}) ≤ volume.real DiskBound :=
    measureReal_mono (inter_subset_left.trans hDiskSub) hDiskFin
  refine ⟨?_,?_⟩
  · convert hRaw.1 using 1
    · simp_rw [add_comm (x i),mul_pow,mul_assoc]
      rfl
  have hFinal := hRaw.2.trans (add_le_add (mul_le_mul_of_nonneg_left hArea
    (show 0 ≤ 2*(2*(d i)^2*J*(t i)^2/G)*M by positivity)) le_rfl)
  convert hFinal using 1
  · simp_rw [add_comm (x i),mul_pow,mul_assoc]
    rfl
  · dsimp [Cclip,Cslice,r₀]
    ring


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart
