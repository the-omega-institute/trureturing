/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/RayChart
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The ray and direction enter the averaged chart through seven centered coordinates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.GapQuotient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.RotatedChart
import Mathlib.Algebra.MvPolynomial.Monad

open Filter Asymptotics
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

namespace NymanTaylor
noncomputable section

private def timeProjection : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

private def rayProjection (slope : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![timeProjection, slope • timeProjection]

private theorem rayProjection_apply (slope : ℝ) (z : Fin 2 → ℝ) :
    rayProjection slope z = ![z 0,slope*z 0] := by
  ext i
  fin_cases i <;> rfl

private def timeVariable : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
private def directionVariable : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1

def rayDepth (rho k slope : ℝ) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.bind₁ ![timeVariable, MvPolynomial.C slope*timeVariable]
    ((stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i).truncTotal 4)

private theorem rayDepth_eval (rho k slope : ℝ) (i : Fin 2) (z : Fin 2 → ℝ) :
    (rayDepth rho k slope i).eval z =
      ((stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i).truncTotal 4).eval
        (rayProjection slope z) := by
  unfold rayDepth
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  have he : (fun j => (MvPolynomial.eval z) (![timeVariable,
      MvPolynomial.C slope*timeVariable] j)) = rayProjection slope z := by
    rw [rayProjection_apply]
    funext j
    fin_cases j <;> simp [timeVariable]
  change MvPolynomial.eval (fun j => MvPolynomial.eval z
    (![timeVariable,MvPolynomial.C slope*timeVariable] j)) _ = _
  rw [he]

private theorem actual_ray_depths_taylor
    {rho k slope : ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt branch (0,k)) (hX₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0) :
    let ray (z : Fin 2 → ℝ) := (z 0,k+slope*z 0)
    ((fun z => (branch (ray z)).1-k-(rayDepth rho k slope 0).eval z) =o[𝓝 0]
      (fun z => ‖z‖^(2:ℕ))) ∧
    ((fun z => (branch (ray z)).2-k-(rayDepth rho k slope 1).eval z) =o[𝓝 0]
      (fun z => ‖z‖^(2:ℕ))) := by
  intro ray
  let L := rayProjection slope
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (L.continuous.continuousAt (x := 0)).tendsto
  have hO : (fun z : Fin 2 → ℝ => ‖L z‖ ^ (3:ℕ)) =O[𝓝 0] (fun z => ‖z‖^(3:ℕ)) :=
    (L.isBigO_id (𝓝 0)).norm_norm.pow 3
  have hSmall := hO.trans_isLittleO (isLittleO_norm_pow_norm_pow (by decide : 2 < 3))
  have h := ((actual_stationary_series hRoot hk hX hX₀ hStat).comp_tendsto hL).trans hSmall
  have hVec : (fun z => branch (ray z) - (k+(rayDepth rho k slope 0).eval z,
      k+(rayDepth rho k slope 1).eval z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) := by
    simpa only [Function.comp_def, rayDepth_eval, L, ray, rayProjection_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  constructor <;> apply IsLittleO.of_bound <;> intro ε hε <;>
    filter_upwards [hVec.def hε] with z hz
  · exact (le_of_eq (congrArg norm (sub_sub _ _ _))).trans ((norm_fst_le _).trans hz)
  · exact (le_of_eq (congrArg norm (sub_sub _ _ _))).trans ((norm_snd_le _).trans hz)

def rayOffset (rho k s slope : ℝ) : MvPolynomial (Fin 2) ℝ :=
  let a := gapCoefficientAt rho k
  MvPolynomial.C (slope-s)*timeVariable + MvPolynomial.C (a 2 0+s*a 1 1)*timeVariable^2

def rayRatioCorrection (rho k s slope : ℝ) : MvPolynomial (Fin 2) ℝ :=
  let a := gapCoefficientAt rho k
  MvPolynomial.C (a 1 1)*timeVariable + MvPolynomial.C (a 2 1+(slope+s)*a 1 2)*timeVariable^2

def rayChartPolynomial (rho k s slope : ℝ) (direction ratioFactor : ℝ × ℝ) :
    Fin 7 → MvPolynomial (Fin 2) ℝ :=
  let q := rayRatioCorrection rho k s slope
  ![timeVariable,MvPolynomial.C slope*timeVariable,
    rayDepth rho k slope 0,rayDepth rho k slope 1,
    MvPolynomial.C direction.1*directionVariable+MvPolynomial.C ratioFactor.1*q,
    MvPolynomial.C direction.2*directionVariable+MvPolynomial.C ratioFactor.2*q,
    rayOffset rho k s slope]

def rayChartCoordinates (k slope : ℝ) (W : ℝ → ℝ) (branch : ℝ × ℝ → ℝ × ℝ)
    (direction ratioFactor : ℝ × ℝ) (z : Fin 2 → ℝ) : Fin 7 → ℝ :=
  let p := (z 0,k+slope*z 0)
  let x := branch p
  let d := p.2-W (z 0)
  let τ := ∫ u in (0:ℝ)..1, fderiv ℝ (fun q => (branch q).2-(branch q).1) (z 0,W (z 0)+u*d) (0,1)
  ![z 0,slope*z 0,x.1-k,x.2-k,
    direction.1*z 1+ratioFactor.1*(τ-1),direction.2*z 1+ratioFactor.2*(τ-1),d]

theorem actual_ray_chart_coordinates_taylor
    {rho k s slope : ℝ} {W : ℝ → ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt branch (0,k)) (hX₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (branch (t,W t)).2 = (branch (t,W t)).1)
    (direction ratioFactor : ℝ × ℝ) :
    let Y := rayChartCoordinates k slope W branch direction ratioFactor
    let Q := rayChartPolynomial rho k s slope direction ratioFactor
    Y =O[𝓝 0] (id : (Fin 2 → ℝ) → Fin 2 → ℝ) ∧
      (∀ i, (Q i).eval 0 = 0) ∧
      (fun z => Y z - fun i => (Q i).eval z) =o[𝓝 0] (fun z => ‖z‖ ^ (2 : ℕ)) := by
  intro Y Q
  have hT : Tendsto timeProjection (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (timeProjection.continuous.continuousAt (x := 0)).tendsto
  have hScale : (fun z : Fin 2 → ℝ => (timeProjection z)^2) =O[𝓝 0] (fun z => ‖z‖^(2:ℕ)) :=
    (timeProjection.isBigO_id (𝓝 0)).norm_right.pow 2 |>.congr_right (by intro; rfl)
  obtain ⟨hD,hRatio⟩ := actual_contact_quotient_taylor hRoot hk hX hX₀ hStat
    hW hW₀ hSlope hContact
  obtain ⟨hLower,hUpper⟩ := actual_ray_depths_taylor (slope := slope) hRoot hk hX hX₀ hStat
  have hErr (i : Fin 7) :
      (fun z => Y z i-(Q i).eval z) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) := by
    have hOffset := (hD.comp_tendsto hT).trans_isBigO hScale
    have hRatio' := (hRatio.comp_tendsto hT).trans_isBigO hScale
    fin_cases i
    · simp [Y,Q,rayChartCoordinates,rayChartPolynomial,timeVariable]
    · simp [Y,Q,rayChartCoordinates,rayChartPolynomial,timeVariable]
    · exact hLower
    · exact hUpper
    · refine (hRatio'.const_mul_left ratioFactor.1).congr_left fun z => ?_
      simp [Y,Q,rayChartCoordinates,rayChartPolynomial,rayRatioCorrection,timeVariable,
        directionVariable,timeProjection]
      ring
    · refine (hRatio'.const_mul_left ratioFactor.2).congr_left fun z => ?_
      simp [Y,Q,rayChartCoordinates,rayChartPolynomial,rayRatioCorrection,timeVariable,
        directionVariable,timeProjection]
      ring
    · simpa [Y,Q,rayChartCoordinates,rayChartPolynomial,rayOffset,timeVariable,
        timeProjection,Function.comp_def] using hOffset
  have hApprox : (fun z => Y z - fun i => (Q i).eval z) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) :=
    isLittleO_pi.mpr hErr
  have hQ₀ (i : Fin 7) : (Q i).eval 0 = 0 := by
    have h := ((hErr i).def (c := 1) zero_lt_one).self_of_nhds
    have hv : Y 0 i = (Q i).eval 0 := by simpa [sub_eq_zero] using h
    rw [← hv]
    have hAt : (∫ u in (0:ℝ)..1, fderiv ℝ (fun q => (branch q).2-(branch q).1) (0,
      W 0+u*(k+slope*0-W 0)) (0,1)) = 1 := by
      have hh := ((hRatio.def (c := 1) zero_lt_one).self_of_nhds)
      simpa [sub_eq_zero] using hh
    fin_cases i <;> simp [Y,rayChartCoordinates,hX₀,hW₀] at hAt ⊢ <;> simp [hAt]
  have hQ (i : Fin 7) : (fun z => (Q i).eval z) =O[𝓝 0]
      (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
    have hd : DifferentiableAt ℝ (fun z => (Q i).eval z) 0 :=
      (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
        (Q i) 0 (Set.mem_univ _)).differentiableAt
    simpa only [hQ₀,sub_zero,id_def] using! hd.isBigO_sub
  have hY : Y =O[𝓝 0] (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
    apply isBigO_pi.mpr
    intro i
    have h := ((hErr i).trans_isBigO
      (isLittleO_norm_pow_id (by decide : 1 < 2)).isBigO).isBigO.add (hQ i)
    exact h.congr_left fun z => sub_add_cancel _ _
  exact ⟨hY,hQ₀,hApprox⟩

theorem actual_ray_chart_taylor
    {rho k s slope : ℝ} {W : ℝ → ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt branch (0,k)) (hX₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (branch (t,W t)).2 = (branch (t,W t)).1)
    (base direction ratioFactor : ℝ × ℝ) :
    let Y := rayChartCoordinates k slope W branch direction ratioFactor
    let Q := rayChartPolynomial rho k s slope direction ratioFactor
    let E := spatialExpression rho k base
    let P := MvPowerSeries.pderiv 6 (MvPowerSeries.pderiv 6 E.1.series)
    let M := MvPowerSeries.pderiv 6 E.2.1.series
    let avgA := spatialAveragePolynomial 6 1 (-1) (P.truncTotal 3) Q
    let avgC := spatialAveragePolynomial 6 1 0 (M.truncTotal 3) Q
    ((fun z => energyAverage rho (chartInput k base (Y z)) - avgA.eval z)
      =o[𝓝 0] (fun z => ‖z‖ ^ (2 : ℕ))) ∧
    ((fun z => mixedAverage rho (chartInput k base (Y z)) - avgC.eval z)
      =o[𝓝 0] (fun z => ‖z‖ ^ (2 : ℕ))) := by
  intro Y Q E P M avgA avgC
  obtain ⟨hY,hQ₀,hApprox⟩ := actual_ray_chart_coordinates_taylor
    hRoot hk hX hX₀ hStat hW hW₀ hSlope hContact direction ratioFactor
  obtain ⟨hr,_,_,_,hkPos,_⟩ := moving_stationary_branch hRoot hk
  exact actual_chart_averages_taylor base hr hkPos hY Q hQ₀ hApprox


end
end NymanTaylor
