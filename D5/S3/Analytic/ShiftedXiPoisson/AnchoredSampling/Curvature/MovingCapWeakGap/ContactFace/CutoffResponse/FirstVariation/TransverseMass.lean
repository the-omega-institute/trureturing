/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Odd angular modes cancel in the derivative of the actual uncut mass. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass

noncomputable section

set_option maxHeartbeats 2500000

open Set Filter Real MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactBranchVariableGeometry MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
open private polarChart_smooth mixed_average_at_contact from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open private polar_radius_sine_nonzero_ae from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass

private theorem integral_odd_cos_poly (C₁ C₃ : ℝ) :
    (∫ θ in Ioo (-π) π, |sin θ| * (C₁*cos θ + C₃*(cos θ)^3)) = 0 := by
  let f (θ : ℝ) := |sin θ| * (C₁*cos θ + C₃*(cos θ)^3)
  have hC : Continuous f :=
    continuous_sin.abs.mul ((continuous_const.mul continuous_cos).add (continuous_const.mul (continuous_cos.pow 3)))
  have hShift := intervalIntegral.integral_comp_add_right (a := -π) (b := 0) f π
  rw [neg_add_cancel,zero_add] at hShift
  have hInt : (∫ θ in (-π)..0, f (θ+π)) = -(∫ θ in (-π)..0, f θ) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_nonpos.mpr pi_pos.le)]
    intro θ _
    dsimp [f]
    rw [sin_add_pi,cos_add_pi,abs_neg]
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    ((neg_nonpos.mpr pi_pos.le).trans pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (-π) 0) (hC.intervalIntegrable 0 π), ← hShift,hInt]
  ring

private theorem polar_odd_mixed_moment (F : ℝ → ℝ) (C₁ C₃ : ℝ) :
    (∫ z : PolarPoint, (|sin z.1| * (C₁*cos z.1 + C₃*(cos z.1)^3)) * F z.2.2 ∂polarUnitMeasure) = 0 := by
  unfold polarUnitMeasure
  rw [integral_prod_mul (fun θ => |sin θ| * (C₁ * cos θ + C₃ * (cos θ)^3))
    (fun z : ℝ × ℝ => F z.2), integral_odd_cos_poly, zero_mul]

private theorem transverse_volume_moment {H G k a b C₁ C₃ : ℝ} :
    (∫ z : PolarPoint,
      (3*b/(2*a))*((8*k*(√a)^3/(G*√H)) * |sin z.1| * z.2.2^2) +
      (|sin z.1| * (C₁*cos z.1)) * z.2.2^3 +
      (|sin z.1| * (C₃*(cos z.1)^3)) * z.2.2^2 ∂polarUnitMeasure) =
      (3*b/(2*a))*(32*k*(√a)^3/(3*G*√H)) := by
  let c := 8*k*(√a)^3/(G*√H)
  let f (z : PolarPoint) := (3*b/(2*a)) * (c * |sin z.1| * z.2.2^2)
  let g (z : PolarPoint) := (|sin z.1| * (C₁*cos z.1)) * z.2.2^3
  let h (z : PolarPoint) := (|sin z.1| * (C₃*(cos z.1)^3)) * z.2.2^2
  have compactBox : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have onSupport {u : PolarPoint → ℝ} (hu : Continuous u) : Integrable u polarUnitMeasure := by
    obtain ⟨K,hK⟩ := compactBox.exists_bound_of_continuousOn hu.continuousOn
    exact Integrable.of_bound hu.aestronglyMeasurable K (polarUnitMeasure_ae_mem.mono (fun z hz => hK z hz))
  have hf : Integrable f polarUnitMeasure := onSupport (by unfold f; fun_prop)
  have hg : Integrable g polarUnitMeasure := onSupport (by unfold g; fun_prop)
  have hh : Integrable h polarUnitMeasure := onSupport (by unfold h; fun_prop)
  have hg₀ := polar_odd_mixed_moment (fun x => x^3)  C₁ 0
  have hh₀ := polar_odd_mixed_moment (fun x => x^2)  0 C₃
  change (∫ z : PolarPoint, (f + g + h) z ∂polarUnitMeasure) = _
  rw [show (∫ z, (f + g + h) z ∂polarUnitMeasure) = (∫ z, (f + g) z ∂polarUnitMeasure) + ∫ z, h z ∂polarUnitMeasure from integral_add (hf.add hg) hh, show (∫ z, (f + g) z ∂polarUnitMeasure) = (∫ z, f z ∂polarUnitMeasure) + ∫ z, g z ∂polarUnitMeasure from integral_add hf hg, show ∫ z, g z ∂polarUnitMeasure = 0 by
    simpa [g] using hg₀, show ∫ z, h z ∂polarUnitMeasure = 0 by simpa [h] using hh₀, add_zero, add_zero]
  unfold f c
  rw [integral_const_mul, integral_base_polar_density]

private theorem transverse_cutoff_density_integral {H G k a b : ℝ}
    (hH : 0 < H) (ha : 0 < a) :
    let R' (θ : ℝ) := (b+(4/3)*H*(√a*cos θ/√H)^3/k)/(2*√a)
    (∫ z : PolarPoint,
      (8*z.2.2^2*|sin z.1|/(√H*G)) *
        (3*k*(√a)^2*R' z.1+(cos z.1/√H)*(√a)^4*z.2.2) ∂polarUnitMeasure) =
      (3*b/(2*a))*(32*k*(√a)^3/(3*G*√H)) := by
  intro R'
  let C₁ := 8*(√a)^4/(H*G)
  let C₃ := 16*(√a)^4/(H*G) * (k/k)
  rw [← transverse_volume_moment (C₁ := C₁) (C₃ := C₃)]
  apply integral_congr_ae
  filter_upwards with z
  have hH' : √H ≠ 0 := sqrt_ne_zero'.mpr hH
  have ha' : √a ≠ 0 := sqrt_ne_zero'.mpr ha
  have hHa := sq_sqrt hH.le
  have hAa := sq_sqrt ha.le
  by_cases hG : G = 0
  · simp [hG,C₁,C₃]
  dsimp [R',C₁,C₃]
  field_simp [hG,hH',ha']
  rw [← hHa,← hAa]
  simp only [sqrt_sq (sqrt_nonneg H), sqrt_sq (sqrt_nonneg a)]
  ring

private theorem integral_weighted_derivative_apply
    {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {K : Set Z}
    (hK : IsCompact K) (hSupport : ∀ᵐ z ∂μ, z ∈ K)
    {c g : Z → ℝ} {c' g' : Z → P →L[ℝ] ℝ}
    (hc : ContinuousOn c K) (hg : ContinuousOn g K)
    (hc' : ContinuousOn c' K) (hg' : ContinuousOn g' K) (v : P) :
    let L (z : Z) := (SignType.sign (c z) : ℝ) • (g z • c' z) + |c z| • g' z
    (∫ z, L z ∂μ) v =
      ∫ z, (SignType.sign (c z) : ℝ) * (g z * c' z v) + |c z| * g' z v ∂μ := by
  intro L
  have hRes : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hSupport
  have hSign : Measurable (fun r : ℝ => (SignType.sign r : ℝ)) := by
    have he : (fun r : ℝ => (SignType.sign r : ℝ)) =
        fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
      funext r
      rcases lt_trichotomy 0 r with h | rfl | h
      · simp [h]
      · simp
      · simp [h, not_lt_of_gt h]
    rw [he]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hL : AEStronglyMeasurable L μ := by
    rw [← hRes]
    have hm := hc.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hgM := hg.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hcM := hc'.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have hg'M := hg'.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    have ha := hc.abs.aestronglyMeasurable_of_isCompact (μ := μ) hK hK.measurableSet
    exact (((hSign.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable).smul
      (hgM.smul hcM)).add (ha.smul hg'M)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hg.smul hc')
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc.abs.smul hg')
  have hBound : ∀ᵐ z ∂μ, ‖L z‖ ≤ A+B := by
    filter_upwards [hSupport] with z hz
    have hS : ‖(SignType.sign (c z) : ℝ)‖ ≤ 1 := by
      rcases lt_trichotomy 0 (c z) with h | h | h
      · simp [h]
      · simp [← h]
      · simp [h]
    calc
      ‖L z‖ ≤ ‖(SignType.sign (c z) : ℝ) • (g z • c' z)‖ + ‖|c z| • g' z‖ :=
        norm_add_le _ _
      _ ≤ A+B := by
        rw [norm_smul]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hS).trans (hA z hz)) (hB z hz)
  have hInt : Integrable L μ := Integrable.of_bound hL (A+B) hBound
  rw [ContinuousLinearMap.integral_apply hInt]
  apply integral_congr_ae
  filter_upwards with z
  simp [L]

private theorem weighted_polar_derivative_of_path
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {o : P} {k : ℝ} {path : ℝ → P} {v : P} {c g : P × PolarPoint → ℝ}
    (ho : path k = o) (hPath : HasDerivAt path v k)
    (hc : ∀ z ∈ polarUnitBox, ContDiffAt ℝ 1 c (o,z))
    (hg : ∀ z ∈ polarUnitBox, ContDiffAt ℝ 1 g (o,z))
    {pder : PolarPoint → ℝ}
    (hPoint : ∀ᵐ z ∂polarUnitMeasure, HasDerivAt
      (fun w => |c (path w,z)| * g (path w,z)) (pder z) k)
    (hNonzero : ∀ᵐ z ∂polarUnitMeasure, c (o,z) ≠ 0)
    (hMass : HasFDerivAt (fun p => ∫ z, |c (p,z)| * g (p,z) ∂polarUnitMeasure)
      (∫ z, (SignType.sign (c (o,z)) : ℝ) •
        (g (o,z) • ((fderiv ℝ c (o,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint))) +
        |c (o,z)| • ((fderiv ℝ g (o,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint)) ∂polarUnitMeasure) o) :
    HasDerivAt (fun w => ∫ z, |c (path w,z)| * g (path w,z) ∂polarUnitMeasure)
      (∫ z, pder z ∂polarUnitMeasure) k := by
  let c' (z : PolarPoint) := (fderiv ℝ c (o,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint)
  let g' (z : PolarPoint) := (fderiv ℝ g (o,z)).comp (ContinuousLinearMap.inl ℝ P PolarPoint)
  let L (z : PolarPoint) := (SignType.sign (c (o,z)) : ℝ) • (g (o,z) • c' z) + |c (o,z)| • g' z
  have hBox : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hCL : ContinuousOn (fun z => c (o,z)) polarUnitBox := by
    intro z hz
    exact ((hc z hz).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hGL : ContinuousOn (fun z => g (o,z)) polarUnitBox := by
    intro z hz
    exact ((hg z hz).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hCD : ContinuousOn c' polarUnitBox := by
    intro z hz
    have h := ((hc z hz).continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk continuousAt_id)
    exact (h.clm_comp continuousAt_const).continuousWithinAt
  have hGD : ContinuousOn g' polarUnitBox := by
    intro z hz
    have h := ((hg z hz).continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk continuousAt_id)
    exact (h.clm_comp continuousAt_const).continuousWithinAt
  have hEval := integral_weighted_derivative_apply hBox polarUnitMeasure_ae_mem hCL hGL hCD hGD v
  have h := hMass.comp_hasDerivAt_of_eq k hPath ho.symm
  change HasDerivAt (fun w => ∫ z, |c (path w,z)| * g (path w,z) ∂polarUnitMeasure)
    ((∫ z, L z ∂polarUnitMeasure) v) k at h
  change (∫ z, L z ∂polarUnitMeasure) v =
    ∫ z, (SignType.sign (c (o,z)) : ℝ) * (g (o,z) * c' z v) + |c (o,z)| * g' z v ∂polarUnitMeasure at hEval
  rw [hEval] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [hPoint,hNonzero,polarUnitMeasure_ae_mem] with z hz hNZ hBoxZ
  have hPathZ := hPath.prodMk (hasDerivAt_const k z)
  have ha := ((hc z hBoxZ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    k hPathZ (by simp [ho])
  have hb := ((hg z hBoxZ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    k hPathZ (by simp [ho])
  have hAbs := (hasDerivAt_abs (by simpa [ho] using hNZ : c (path k,z) ≠ 0)).comp k ha
  have hProd := hAbs.mul hb
  have hv := hz.unique hProd
  simpa [ho,c',g',mul_assoc,mul_comm,mul_left_comm] using hv

theorem actual_transverse_mass_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx : ContDiffAt ℝ 1 x (0,k)) (hxLine : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let G := jointSeparation rho (0,k,k)
    HasDerivAt (fun w => actualPolarMass rho S W x ((0,w),a+b'*(w-k)))
      ((3*b'/(2*a))*(32*k*(√a)^3/(3*G*√H))) k := by
  intro H D a hS G
  let p₀ : LevelParameter := ((0,k),a)
  let chart := polarChart (H := H) (D := D) W x
  let c := mixedAverage rho ∘ chart
  let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
  let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
  let F (u : PolarArguments) := energyAverage rho (chart u) -
    (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
  let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
  let c₁ (u : LevelParameter × PolarPoint) := c ((u.1,u.2.1,u.2.2.1),rad (u.1,u.2.1,u.2.2.1)*u.2.2.2)
  let g₁ (u : LevelParameter × PolarPoint) :=
    let r := rad (u.1,u.2.1,u.2.2.1)
    4*r^2*u.2.2.2/(√H*√D*U ((u.1,u.2.1,u.2.2.1),r*u.2.2.2))
  have hx₀ := hxLine.self_of_nhds
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hChart (z : ℝ × ℝ) (r : ℝ) :
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) := by
    simp [chart,polarChart,p₀,hW₀,hx₀]
  have hChartSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 chart ((p₀,z),r) :=
    polarChart_smooth hW hx z r
  have hC (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 c ((p₀,z),r) := by
    have h : ContDiffAt ℝ 1 (mixedAverage rho) (chart ((p₀,z),r)) := by
      rw [hChart]
      exact actual_mixed_has_smooth_derivative_average hRho hk₀.ne' _
    exact h.comp _ (hChartSmooth z r)
  have hg (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 g ((p₀,z),r) ∧ g ((p₀,z),r) = G := by
    let lift (u : PolarArguments) := (chart u,(1:ℝ))
    have hLift : ContDiffAt ℝ 1 lift ((p₀,z),r) := (hChartSmooth z r).prodMk contDiffAt_const
    have hSeg : ContDiff ℝ 1 sampleSegment := by unfold sampleSegment sampleBase; fun_prop
    have hBase : sampleSegment (lift ((p₀,z),r)) = (0,k,(k,k),(k,k)) := by
      change sampleSegment (chart ((p₀,z),r),1) = _
      rw [hChart]
      simp [sampleSegment,sampleBase]
    have h := cap_rotation_separation_smooth hRho hk₀
    have hs := h.1
    change ContDiffAt ℝ 1 (capRotationSeparation rho) (0,k,(k,k),(k,k)) at hs
    rw [← hBase] at hs
    refine ⟨hs.comp ((p₀,z),r) (hSeg.contDiffAt.comp ((p₀,z),r) hLift),?_⟩
    change capRotationSeparation rho (sampleSegment (lift ((p₀,z),r))) = G
    rw [hBase]
    exact h.2
  have hU (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) = G := by
    let u₀ := ((p₀,z),r)
    let inside (u : PolarArguments) := (g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2
    have h : inside u₀ = G^2 := by simp [inside,u₀,p₀,(hg z r).2]
    have hSmooth : ContDiffAt ℝ 1 inside u₀ := by
      have hg' := (hg z r).1
      have hc' := hC z r
      have hh := hChartSmooth z r
      unfold inside u₀
      fun_prop (disch := assumption)
    refine ⟨hSmooth.sqrt (by rw [h]; positivity),?_⟩
    change √(inside u₀) = G
    rw [h,sqrt_sq hG.le]
  have hFSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 F ((p₀,z),r) := by
    let u₀ := ((p₀,z),r)
    have hES : ContDiffAt ℝ 1 (energyAverage rho) (chart u₀) := by
      rw [hChart]
      exact actual_energy_has_smooth_hessian_average hRho hk₀.ne' _
    have hE' := hES.comp u₀ (hChartSmooth z r)
    have hDen : U u₀+g u₀ ≠ 0 := by
      rw [(hU z r).2,(hg z r).2]
      positivity
    have hQuot := ((contDiffAt_const (c := (2:ℝ))).mul ((hC z r).pow 2)).div
      ((hU z r).1.add (hg z r).1) hDen
    have ht : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.1.1^2) u₀ := by fun_prop
    have hz : ContDiffAt ℝ 1 (fun u : PolarArguments => 1-u.1.2.2^2) u₀ := by fun_prop
    have hb : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.2) u₀ := by fun_prop
    exact (hE'.sub ((ht.mul hQuot).mul hz)).sub hb
  have hBase (z : ℝ × ℝ) (r : ℝ) : F ((p₀,z),r) = r^2-a := by
    have hE := energy_average_at_contact hRoot hk (r*cos z.1/√H,r*sin z.1/√D)
    change energyAverage rho (chart ((p₀,z),r)) -
      (p₀.1.1)^2*(2*(c ((p₀,z),r))^2/(U ((p₀,z),r)+g ((p₀,z),r)))*(1-z.2^2)-p₀.2 = _
    rw [hChart,hE]
    simp only [p₀,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,sub_left_inj]
    change H*(r*cos z.1/√H)^2+D*(r*sin z.1/√D)^2 = r^2
    exact D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell.ellipse_value_via_ellipse hH hD r z.1
  have hRad (z : ℝ × ℝ) :
      rad (p₀,z) = √a ∧ ContDiffAt ℝ 1 rad (p₀,z) := by
    have hSlope := smooth_radial_derivative_of_base_quadratic
      ((hFSmooth z (√a)).differentiableAt (by simp)) (hBase z)
    have hZero (r : ℝ) (hr' : r ∈ Icc (√a/2) S) : F ((p₀,z),r) = 0 ↔ r = √a := by
      rw [hBase z, sub_eq_zero]
      have hSq : (√a)^2 = a := sq_sqrt ha.le
      have hrNonneg : 0 ≤ r := (by positivity : 0 ≤ √a/2).trans hr'.1
      constructor
      · intro he
        have hProd : (r-√a)*(r+√a) = 0 := by nlinarith only [he,hSq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right
          (add_pos_of_nonneg_of_pos hrNonneg (sqrt_pos.mpr ha)).ne')
      · rintro rfl
        exact hSq
    have h := smooth_unique_radial_root (show √a ∈ Ioo (√a/2) S from ⟨half_lt_self (sqrt_pos.mpr ha),hS⟩)
      (hFSmooth z (√a)) (by rw [hSlope]; positivity)
      (fun r _ => (hFSmooth z r).continuousAt) hZero
    exact ⟨h.1,h.2.1⟩
  let project (y : LevelParameter × PolarPoint) : LevelParameter × (ℝ × ℝ) :=
    (y.1,y.2.1,y.2.2.1)
  let atRadius (y : LevelParameter × PolarPoint) : PolarArguments :=
    (project y,rad (project y)*y.2.2.2)
  have hRD (z : PolarPoint) : ContDiffAt ℝ 1 (rad ∘ project) (p₀,z) :=
    (hRad (z.1,z.2.1)).2.comp (p₀,z) (by unfold project; fun_prop)
  have hAtS (z : PolarPoint) : ContDiffAt ℝ 1 atRadius (p₀,z) :=
    (show ContDiffAt ℝ 1 project (p₀,z) by unfold project; fun_prop).prodMk
      ((hRD z).mul (by fun_prop : ContDiffAt ℝ 1 (fun y : LevelParameter × PolarPoint => y.2.2.2) (p₀,z)))
  have hCD (z : PolarPoint) : ContDiffAt ℝ 1 c₁ (p₀,z) := by
    change ContDiffAt ℝ 1 (c ∘ atRadius) (p₀,z)
    exact (hC (z.1,z.2.1) (rad (project (p₀,z))*z.2.2)).comp (p₀,z) (hAtS z)
  have hGD (z : PolarPoint) : ContDiffAt ℝ 1 g₁ (p₀,z) := by
    have hNum : ContDiffAt ℝ 1 (fun y : LevelParameter × PolarPoint => 4*(rad ∘ project) y^2*y.2.2.2) (p₀,z) :=
      (contDiffAt_const.mul ((hRD z).pow 2)).mul
        (by fun_prop : ContDiffAt ℝ 1 (fun y : LevelParameter × PolarPoint => y.2.2.2) (p₀,z))
    have hDen := (contDiffAt_const (c := √H*√D)).mul
      (((hU (z.1,z.2.1) (rad (project (p₀,z))*z.2.2)).1).comp (p₀,z) (hAtS z))
    refine hNum.div hDen ?_
    change √H*√D*U (atRadius (p₀,z)) ≠ 0
    rw [show atRadius (p₀,z) = ((p₀,z.1,z.2.1),rad (project (p₀,z))*z.2.2) from rfl,
      (hU (z.1,z.2.1) _).2]
    positivity
  have hrform (z : PolarPoint) : rad (p₀,z.1,z.2.1) = √a := (hRad (z.1,z.2.1)).1
  let b (w : ℝ) := a+b'*(w-k)
  let path (w : ℝ) : LevelParameter := ((0,w),b w)
  let v : LevelParameter := ((0,1),b')
  have ho : path k = p₀ := by simp [path,b,p₀]
  have hPath : HasDerivAt path v k :=
    ((hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)).prodMk (by
      simpa [b] using ((((hasDerivAt_id k).sub_const k).const_mul b').const_add a))
  let R' (θ : ℝ) := (b'+(4/3)*H*(√a*cos θ/√H)^3/k)/(2*√a)
  let pder (z : PolarPoint) :=
    (8*z.2.2^2*|sin z.1|/(√H*G)) *
      (3*k*(√a)^2*R' z.1+(cos z.1/√H)*(√a)^4*z.2.2)
  have hK : ∀ᵐ z ∂polarUnitMeasure, z.2.2*sin z.1 ≠ 0 := by
    simpa [polarUnitMeasure] using (polar_radius_sine_nonzero_ae (k := 1) one_ne_zero)
  have hNonzero : ∀ᵐ z ∂polarUnitMeasure, c₁ (p₀,z) ≠ 0 := by
    filter_upwards [hK] with z hz
    change c ((p₀,z.1,z.2.1),rad (p₀,z.1,z.2.1)*z.2.2) ≠ 0
    rw [hrform z]
    change mixedAverage rho (chart ((p₀,z.1,z.2.1),√a*z.2.2)) ≠ 0
    rw [hChart,mixed_average_at_contact hRoot hk]
    change (2*D)*k*(√a*z.2.2*sin z.1/√D) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by positivity) hk₀.ne')
      (div_ne_zero (by simpa [mul_assoc] using mul_ne_zero (sqrt_ne_zero'.mpr ha) hz)
        (sqrt_ne_zero'.mpr hD))
  have hPoint : ∀ᵐ z ∂polarUnitMeasure, HasDerivAt
      (fun w => |c₁ (path w,z)| * g₁ (path w,z)) (pder z) k := by
    filter_upwards [hK,polarUnitMeasure_ae_mem] with z hNZ hz
    have hu : 0 < z.2.2 := lt_of_le_of_ne hz.2.2.1 (left_ne_zero_of_mul hNZ).symm
    have hJet := actual_transverse_density_jet (b' := b') hRoot hk hW₀ hxLine hStat z.1 hu hS
    have hcCoef : 4*(2*D/√D)/(√H*√D*G) = 8/(√H*G) := by
      have hDn := sqrt_ne_zero'.mpr hD
      by_cases hGn : G = 0
      · simp [hGn]
      field_simp [hDn,sqrt_ne_zero'.mpr hH,hGn]
      rw [sq_sqrt (show 0 ≤ D from hD.le)]
      field_simp [show D ≠ 0 from hD.ne']
      norm_num
    convert hJet using 1
    · funext w
      simp [path,b,c₁,g₁,rad,F,chart,polarChart,c,g,U,sqrt_sq_eq_abs,H,D,a]
    · dsimp [pder,R']
      rw [show (4*(2*D/√D)*z.2.2^2*|sin z.1|/(√H*√D*G)) =
          (4*(2*D/√D)/(√H*√D*G))*z.2.2^2*|sin z.1| by ring, hcCoef]
      ring
  have hMass := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx hS).2.2.2.2
  have hResult := weighted_polar_derivative_of_path ho hPath
    (fun z _ => hCD z) (fun z _ => hGD z) hPoint hNonzero hMass
  change HasDerivAt (fun w => actualPolarMass rho S W x (path w))
    (∫ z, pder z ∂polarUnitMeasure) k at hResult
  have hInt := transverse_cutoff_density_integral (G := G) (k := k) (b := b') hH ha
  change (∫ z, pder z ∂polarUnitMeasure) = _ at hInt
  rwa [hInt] at hResult

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass
