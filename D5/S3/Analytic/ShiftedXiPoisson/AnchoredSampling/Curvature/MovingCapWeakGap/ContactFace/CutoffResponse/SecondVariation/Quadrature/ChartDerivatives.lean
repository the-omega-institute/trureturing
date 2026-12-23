/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/ChartDerivatives
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Partial derivatives of the actual polar cutoff and radial amplitude. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.DerivativeCalculus
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

/-! Partial derivatives of the actual polar cutoff and radial amplitude. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchActiveRateGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactCurve
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ProfileRegularity

private theorem actual_polar_averages_second_derivative
    {rho k slope H D : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (r θ beta : ℝ) :
    let ray (t : ℝ) := (t,k+slope*t)
    let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    let gap (t : ℝ) := (ray t).2-W t
    let dir := sampleInclusion (r*cos θ/√H,r*sin θ/√D)
    let K (g : CapRotation → ℝ) :=
      let A := fderiv ℝ g (path 0)
      let B := fderiv ℝ (fderiv ℝ g) (path 0)
      let a := deriv path 0
      let c := deriv gap 0 • dir
      let d := iteratedDeriv 2 path 0
      let e := iteratedDeriv 2 gap 0 • dir
      (B a a + A d, B a c + B c a + A e, B c c)
    let gm (p : CapRotation) := fderiv ℝ (capRotationMixed rho) p dir
    let ge (p : CapRotation) := fderiv ℝ (fderiv ℝ (referenceEnergy rho)) p dir dir
    let chart (t : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),r)
    iteratedDeriv 2 (fun t => mixedAverage rho (chart t)) 0 =
      (K gm).1 + (K gm).2.1/2 + (K gm).2.2/3 ∧
    iteratedDeriv 2 (fun t => energyAverage rho (chart t)) 0 =
      (K ge).1/2 + (K ge).2.1/6 + (K ge).2.2/12 := by
  intro ray path gap dir K gm ge chart
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 :=
    (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 :=
    contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 2 path 0 := contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  have hgm : ContDiffAt ℝ 2 gm (path 0) := by
    rw [hpath₀]
    exact ((cap_rotation_smooth hRho hk.ne').fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hge : ContDiffAt ℝ 2 ge (path 0) := by
    rw [hpath₀]
    have h := ((referenceSmooth_four hRho hk.ne').fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)
    exact (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hSegment (t s : ℝ) : sampleSegment (chart t,s) = path t+(s*gap t) • dir := by
    simp [sampleSegment,sampleBase,chart,polarChart,path,gap,dir,smul_smul,ray]
  have hDisp (t s : ℝ) : sampleDisplacement (chart t,s) = dir := rfl
  constructor
  · have hEq (t : ℝ) : mixedAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+0*s)*gm (path t+(s*gap t) • dir) := by
      simp [mixedAverage,gm,hSegment,hDisp]
    simp only [hEq]
    rw [translated_ray_weighted_average_second_derivative hgm hpath hgap hgap₀]
    dsimp only [K]
    ring
  · have hEq (t : ℝ) : energyAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+(-1)*s)*ge (path t+(s*gap t) • dir) := by
      unfold energyAverage ge
      simp only [hSegment,hDisp,neg_one_mul,sub_eq_add_neg]
    simp only [hEq]
    rw [translated_ray_weighted_average_second_derivative hge hpath hgap hgap₀]
    dsimp only [K]
    ring


theorem actual_polar_averages_first_derivative
    {rho k slope H D : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (r θ beta : ℝ) :
    let ray (t : ℝ) := (t,k+slope*t)
    let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    let gap (t : ℝ) := (ray t).2-W t
    let dir := sampleInclusion (r*cos θ/√H,r*sin θ/√D)
    let K (g : CapRotation → ℝ) :=
      let A := fderiv ℝ g (path 0)
      (A (deriv path 0), A (deriv gap 0 • dir))
    let gm (p : CapRotation) := fderiv ℝ (capRotationMixed rho) p dir
    let ge (p : CapRotation) := fderiv ℝ (fderiv ℝ (referenceEnergy rho)) p dir dir
    let chart (t : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),r)
    deriv (fun t => mixedAverage rho (chart t)) 0 =
      (K gm).1 + (K gm).2/2 ∧
    deriv (fun t => energyAverage rho (chart t)) 0 =
      (K ge).1/2 + (K ge).2/6 := by
  intro ray path gap dir K gm ge chart
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 :=
    (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 :=
    contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 2 path 0 := contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  have hgm : ContDiffAt ℝ 2 gm (path 0) := by
    rw [hpath₀]
    exact ((cap_rotation_smooth hRho hk.ne').fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hge : ContDiffAt ℝ 2 ge (path 0) := by
    rw [hpath₀]
    have h := ((referenceSmooth_four hRho hk.ne').fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)
    exact (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hSegment (t s : ℝ) : sampleSegment (chart t,s) = path t+(s*gap t) • dir := by
    simp [sampleSegment,sampleBase,chart,polarChart,path,gap,dir,smul_smul,ray]
  have hDisp (t s : ℝ) : sampleDisplacement (chart t,s) = dir := rfl
  constructor
  · have hEq (t : ℝ) : mixedAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+0*s)*gm (path t+(s*gap t) • dir) := by
      simp [mixedAverage,gm,hSegment,hDisp]
    simp only [hEq]
    rw [translated_ray_weighted_average_first_derivative (hgm.of_le (by norm_num)) (hpath.of_le (by norm_num)) (hgap.of_le (by norm_num)) hgap₀]
    dsimp only [K]
    ring
  · have hEq (t : ℝ) : energyAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+(-1)*s)*ge (path t+(s*gap t) • dir) := by
      unfold energyAverage ge
      simp only [hSegment,hDisp,neg_one_mul,sub_eq_add_neg]
    simp only [hEq]
    rw [translated_ray_weighted_average_first_derivative (hge.of_le (by norm_num)) (hpath.of_le (by norm_num)) (hgap.of_le (by norm_num)) hgap₀]
    dsimp only [K]
    ring


theorem actual_polar_energy_time_then_radius_derivative
    {rho k slope H D : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (r θ beta : ℝ) :
    let ray (t : ℝ) := (t,k+slope*t)
    let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    let gap (t : ℝ) := (ray t).2-W t
    let v := sampleInclusion (cos θ/√H,sin θ/√D)
    let G (p : CapRotation) := ((fderiv ℝ (fderiv ℝ (referenceEnergy rho))) p) v v
    let A := fderiv ℝ G (path 0)
    let c := A (deriv path 0)/2
    let e := A (deriv gap 0 • v)/6
    let E (t r' : ℝ) := energyAverage rho
      (polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),r'))
    (∀ r' : ℝ, deriv (fun t => E t r') 0 = c*r'^2+e*r'^3) ∧
      deriv (fun r' => deriv (fun t => E t r') 0) r = 2*c*r+3*e*r^2 := by
  intro ray path gap v G A c e E
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,ray,hx₀]
  have hG : ContDiffAt ℝ 2 G (path 0) := by
    rw [hpath₀]
    have h := ((referenceSmooth_four hRho hk.ne').fderiv_right (m := 3) (by norm_num)).fderiv_right
      (m := 2) (by norm_num)
    exact (h.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hPoly (r' : ℝ) : deriv (fun t => E t r') 0 = c*r'^2+e*r'^3 := by
    let dir := sampleInclusion (r'*cos θ/√H,r'*sin θ/√D)
    have hScale : dir = r' • v := by
      dsimp only [dir,v]
      rw [← map_smul]
      congr 1
      ext <;> simp <;> ring
    let ge (p : CapRotation) :=
      ((fderiv ℝ (fderiv ℝ (referenceEnergy rho))) p) dir dir
    have hge : ge = fun p => r'^2 * G p := by
      funext p
      simp only [ge,G,hScale,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    have hDeriv : fderiv ℝ ge (path 0) = r'^2 • A := by
      rw [hge]
      exact fderiv_const_mul (hG.differentiableAt (by norm_num)) _
    have h := (actual_polar_averages_first_derivative
      (slope := slope) (H := H) (D := D) (b := b) hRho hk hW₀ hW hx₀ hx r' θ beta).2
    change deriv (fun t => E t r') 0 =
      fderiv ℝ ge (path 0) (deriv path 0)/2 +
        fderiv ℝ ge (path 0) (deriv gap 0 • dir)/6 at h
    rw [h,hDeriv,hScale]
    rw [smul_comm (deriv gap 0) r' v]
    simp only [c,e,ContinuousLinearMap.smul_apply,smul_eq_mul,map_smul]
    ring
  refine ⟨hPoly,?_⟩
  rw [funext hPoly]
  have h2 : HasDerivAt (fun z : ℝ => c*z^2) (2*c*r) r := by
    convert (((hasDerivAt_id r).pow 2).const_mul c) using 1 <;> norm_num [id] <;> ring
  have h3 : HasDerivAt (fun z : ℝ => e*z^3) (3*e*r^2) r := by
    convert (((hasDerivAt_id r).pow 3).const_mul e) using 1 <;> norm_num [id] <;> ring
  exact (h2.add h3).deriv


theorem actual_polar_cutoff_time_and_mixed_slices
    {rho k slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) (θ beta r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a →
    let ray (t : ℝ) := (t,k+slope*t)
    let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    let gap (t : ℝ) := (ray t).2-W t
    let dir := sampleInclusion (cos θ/√H,sin θ/√D)
    let G := jointSeparation rho (0,k,k)
    let m₀ := (2*D)*k*(sin θ/√D)
    let A := fderiv ℝ (fun p => (fderiv ℝ (fderiv ℝ (referenceEnergy rho)) p) dir dir) (path 0)
    let e₁ := A (deriv path 0)/2
    let e₂ := A (deriv gap 0 • dir)/6
    let chart (t s : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),s)
    let c (t s : ℝ) := mixedAverage rho (chart t s)
    let g (t s : ℝ) := capRotationSeparation rho (sampleSegment (chart t s,1))
    let U (t s : ℝ) := √((g t s)^2+4*t^4*(gap t)^2*(c t s)^2)
    let E (t s : ℝ) := energyAverage rho (chart t s)
    let F (t s : ℝ) := E t s - t^2*(2*(c t s)^2/(U t s+g t s))*(1-beta^2)-b t
    (∀ s : ℝ, deriv (fun t => F t s) 0 = e₁*s^2+e₂*s^3-deriv b 0) ∧
    deriv (fun s => deriv (fun t => F t s) 0) r = 2*e₁*r+3*e₂*r^2 ∧
    (∀ s : ℝ, iteratedDeriv 2 (fun t => F t s) 0 =
      iteratedDeriv 2 (fun t => E t s) 0 - iteratedDeriv 2 b 0 -
      2*(s*m₀)^2/G*(1-beta^2)) := by
  intro H D a hb₀ ray path gap dir G m₀ A e₁ e₂ chart c g U E F
  obtain ⟨hRho,_,_,_,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 := (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 := contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 2 path 0 := contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  have hgBase := cap_rotation_separation_smooth_two hRho hk₀
  have hGdiff : ContDiffAt ℝ 2 (capRotationSeparation rho) (path 0) := by
    rw [hpath₀]
    exact hgBase.1
  have hEnergy := actual_polar_energy_time_then_radius_derivative
    (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx r θ beta
  have hE₁ : (∀ s : ℝ, deriv (fun t => E t s) 0 = e₁*s^2+e₂*s^3) ∧
      deriv (fun s => deriv (fun t => E t s) 0) r = 2*e₁*r+3*e₂*r^2 := hEnergy
  have hSlice (s : ℝ) :
      deriv (fun t => F t s) 0 = deriv (fun t => E t s) 0-deriv b 0 ∧
      iteratedDeriv 2 (fun t => F t s) 0 = iteratedDeriv 2 (fun t => E t s) 0 -
      iteratedDeriv 2 b 0 - 2*(s*m₀)^2/G*(1-beta^2) := by
    have hDir : sampleInclusion (s*cos θ/√H,s*sin θ/√D) = s • dir := by
      dsimp only [dir]
      rw [← map_smul]
      congr 1
      ext <;> simp <;> ring
    let coords (t : ℝ) := (((ray t,b t),(θ,beta)),s)
    have hCurve : ContDiffAt ℝ 2 coords 0 :=
      ((hray.prodMk hb).prodMk contDiffAt_const).prodMk contDiffAt_const
    have hCoords₀ : coords 0 = ((((0,k),a),(θ,beta)),s) := by simp [coords,hray₀,hb₀]
    have hcDiff : ContDiffAt ℝ 2 (fun t => c t s) 0 := by
      let cf := mixedAverage rho ∘ polarChart (H := H) (D := D) W x
      have hf : ContDiffAt ℝ 2 cf (coords 0) := hCoords₀.symm ▸ (hData (θ,beta) s).2.1
      exact hf.comp 0 hCurve
    have hChart₀ : chart 0 s = ((0,k,k,k),0,(s*cos θ/√H,s*sin θ/√D)) := by
      change polarChart (H := H) (D := D) W x (coords 0) = _
      rw [hCoords₀]
      exact (hData (θ,beta) s).1
    have hc₀ : c 0 s = s*m₀ := by
      change mixedAverage rho (chart 0 s) = _
      rw [hChart₀,mixed_average_at_contact hRoot hk]
      dsimp only [m₀]
      ring
    have hgEq (t : ℝ) : g t s = capRotationSeparation rho (path t+gap t • (s • dir)) := by
      simp [g,sampleSegment,sampleBase,chart,polarChart,path,gap,hDir]
      rfl
    have hp : ContDiffAt ℝ 2 (fun t => path t+gap t • (s • dir)) 0 :=
      hpath.add (hgap.smul contDiffAt_const)
    have hp₀ : path 0+gap 0 • (s • dir) = path 0 := by simp [hgap₀]
    have hgDiff : ContDiffAt ℝ 2 (fun t => g t s) 0 := by
      simp only [hgEq]
      have hgAt : ContDiffAt ℝ 2 (capRotationSeparation rho) (path 0+gap 0 • (s • dir)) :=
        hp₀.symm ▸ hGdiff
      exact hgAt.comp 0 hp
    have hg₀ : g 0 s = G := by rw [hgEq,hp₀,hpath₀]; exact hgBase.2
    have hChart : ContDiffAt ℝ 2 (fun t => chart t s) 0 := by
      have hSmooth := polarChart_smooth_two (H := H) (D := D) (a := a) hW hx (θ,beta) s
      have h := hCoords₀.symm ▸ hSmooth
      exact h.comp 0 hCurve
    have hEDiff : ContDiffAt ℝ 2 (fun t => E t s) 0 := by
      have h : ContDiffAt ℝ 2 (energyAverage rho) (chart 0 s) := by
        rw [hChart₀]
        exact actual_energy_has_second_order_hessian_average hRho hk₀.ne' _
      exact h.comp 0 hChart
    have h := polar_cutoff_time_slices hgDiff (hg₀.symm ▸ hG) hgap hcDiff hEDiff hb beta
    change deriv (fun t => F t s) 0 = _ ∧
      iteratedDeriv 2 (fun t => F t s) 0 =
      iteratedDeriv 2 (fun t => E t s) 0 - iteratedDeriv 2 b 0 -
      2*(c 0 s)^2/(g 0 s)*(1-beta^2) at h
    simpa only [hc₀,hg₀] using h
  refine ⟨fun s => (hSlice s).1.trans (by rw [hE₁.1 s]),?_,fun s => (hSlice s).2⟩
  rw [funext (fun s => (hSlice s).1),deriv_sub_const]
  exact hE₁.2


theorem actual_polar_amplitude_derivatives
    {rho k slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) (θ beta z r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a →
    let ray (t : ℝ) := (t,k+slope*t)
    let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    let gap (t : ℝ) := (ray t).2-W t
    let dir := sampleInclusion (cos θ/√H,sin θ/√D)
    let G := jointSeparation rho (0,k,k)
    let m₀ := (2*D)*k*(sin θ/√D)
    let dm := fderiv ℝ (fun p => fderiv ℝ (capRotationMixed rho) p dir) (path 0)
    let m₁ := dm (deriv path 0)
    let m₂ := dm (deriv gap 0 • dir)/2
    let dg := fderiv ℝ (capRotationSeparation rho) (path 0)
    let g₁ := dg (deriv path 0)
    let g₂ := dg (deriv gap 0 • dir)
    let B := fderiv ℝ (fderiv ℝ (fun p => fderiv ℝ (capRotationMixed rho) p dir)) (path 0)
    let L := fderiv ℝ (fderiv ℝ (capRotationSeparation rho)) (path 0)
    let h := deriv path 0
    let h' := iteratedDeriv 2 path 0
    let j := deriv gap 0 • dir
    let j' := iteratedDeriv 2 gap 0 • dir
    let m₃ := B h h+dm h'
    let m₄ := (B h j+B j h+dm j')/2
    let m₅ := B j j/3
    let g₃ := L h h+dg h'
    let g₄ := L h j+L j h+dg j'
    let g₅ := L j j
    let q₁ := m₁/G - m₀*g₁/G^2
    let q₂ := m₂/G - m₀*g₂/G^2
    let q₃ := m₃/G-2*m₁*g₁/G^2-m₀*g₃/G^2+2*m₀*g₁^2/G^3
    let q₄ := m₄/G-2*(m₁*g₂+m₂*g₁)/G^2-m₀*g₄/G^2+4*m₀*g₁*g₂/G^3
    let q₅ := m₅/G-2*m₂*g₂/G^2-m₀*g₅/G^2+2*m₀*g₂^2/G^3
    let chart (t s : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),s)
    let c (t s : ℝ) := mixedAverage rho (chart t s)
    let g (t s : ℝ) := capRotationSeparation rho (sampleSegment (chart t s,1))
    let U (t s : ℝ) := √((g t s)^2+4*t^4*(gap t)^2*(c t s)^2)
    let A (t s : ℝ) := 4*s^2*z*c t (s*z)/(√H*√D*U t (s*z))
    (∀ s : ℝ, deriv (fun t => A t s) 0 =
      4/(√H*√D)*(z^2*q₁*s^3+z^3*q₂*s^4)) ∧
    deriv (fun s => deriv (fun t => A t s) 0) r =
      4/(√H*√D)*(3*z^2*q₁*r^2+4*z^3*q₂*r^3) ∧
    (∀ s : ℝ, iteratedDeriv 2 (fun t => A t s) 0 =
      4/(√H*√D)*(z^2*q₃*s^3+z^3*q₄*s^4+z^4*q₅*s^5)) := by
  intro H D a hb₀ ray path gap dir G m₀ dm m₁ m₂ dg g₁ g₂ B L h h' j j' m₃ m₄ m₅ g₃ g₄ g₅
    q₁ q₂ q₃ q₄ q₅ chart c g U A
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hJ : √H*√D ≠ 0 := mul_ne_zero (sqrt_pos.mpr hH).ne' (sqrt_pos.mpr hD).ne'
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 := (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 := contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 2 path 0 := contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  have hgBase := cap_rotation_separation_smooth_two hRho hk₀
  have hGdiff : ContDiffAt ℝ 2 (capRotationSeparation rho) (path 0) := by
    rw [hpath₀]
    exact hgBase.1
  have hPoly (s : ℝ) : deriv (fun t => A t s) 0 =
      4/(√H*√D)*(z^2*q₁*s^3+z^3*q₂*s^4) ∧
      iteratedDeriv 2 (fun t => A t s) 0 =
        4/(√H*√D)*(z^2*q₃*s^3+z^3*q₄*s^4+z^4*q₅*s^5) := by
    let v := s*z
    have hDir : sampleInclusion (v*cos θ/√H,v*sin θ/√D) = v • dir := by
      dsimp only [dir]
      rw [← map_smul]
      congr 1
      ext <;> simp <;> ring
    have hCurve : ContDiffAt ℝ 2 (fun t : ℝ => (((ray t,b t),(θ,beta)),v)) 0 :=
      ((hray.prodMk hb).prodMk contDiffAt_const).prodMk contDiffAt_const
    have hcDiff : ContDiffAt ℝ 2 (fun t => c t v) 0 := by
      let cf := mixedAverage rho ∘ polarChart (H := H) (D := D) W x
      have hf : ContDiffAt ℝ 2 cf (((ray 0,b 0),(θ,beta)),v) := by
        simpa only [hray₀,hb₀] using (hData (θ,beta) v).2.1
      exact hf.comp 0 hCurve
    have hc₀ : c 0 v = v*m₀ := by
      change mixedAverage rho (chart 0 v) = _
      have hcChart : chart 0 v = ((0,k,k,k),0,(v*cos θ/√H,v*sin θ/√D)) := by
        simpa only [chart,hray₀,hb₀] using (hData (θ,beta) v).1
      rw [hcChart,mixed_average_at_contact hRoot hk]
      dsimp only [m₀]
      ring
    have hc₁ : deriv (fun t => c t v) 0 = v*m₁+v^2*m₂ := by
      have h := (actual_polar_averages_first_derivative (slope := slope) (H := H)
        (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx v θ beta).1
      change deriv (fun t => c t v) 0 =
        (fderiv ℝ (fun p => fderiv ℝ (capRotationMixed rho) p
          (sampleInclusion (v*cos θ/√H,v*sin θ/√D))) (path 0)) (deriv path 0) +
        (fderiv ℝ (fun p => fderiv ℝ (capRotationMixed rho) p
          (sampleInclusion (v*cos θ/√H,v*sin θ/√D))) (path 0))
            (deriv gap 0 • sampleInclusion (v*cos θ/√H,v*sin θ/√D))/2 at h
      rw [hDir] at h
      simp only [map_smul,smul_eq_mul] at h
      have hf : DifferentiableAt ℝ (fun p => fderiv ℝ (capRotationMixed rho) p dir) (path 0) := by
        rw [hpath₀]
        exact (((cap_rotation_smooth hRho hk₀.ne').fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt (by norm_num)
      rw [h,fderiv_const_mul hf]
      dsimp only [m₁,m₂,dm]
      simp only [smul_apply,map_smul,smul_eq_mul]
      ring
    have hc₂ : iteratedDeriv 2 (fun t => c t v) 0 = v*m₃+v^2*m₄+v^3*m₅ := by
      let GM (p : CapRotation) := fderiv ℝ (capRotationMixed rho) p dir
      have hGM : ContDiffAt ℝ 2 GM (path 0) := by
        rw [hpath₀]
        exact ((cap_rotation_smooth hRho hk₀.ne').fderiv_right (by norm_num)).clm_apply contDiffAt_const
      have hm := (actual_polar_averages_second_derivative (slope := slope) (H := H)
        (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx v θ beta).1
      dsimp only at hm
      rw [hDir] at hm
      simp only [map_smul,smul_eq_mul] at hm
      rw [hm]
      have hF : fderiv ℝ (fun p => v*GM p) (path 0) = v • fderiv ℝ GM (path 0) :=
        fderiv_const_mul (hGM.differentiableAt (by norm_num)) _
      have hF2 : fderiv ℝ (fderiv ℝ (fun p => v*GM p)) (path 0) =
          v • fderiv ℝ (fderiv ℝ GM) (path 0) := by
        have hLoc : (fderiv ℝ (fun p' => v*GM p')) =ᶠ[𝓝 (path 0)]
            (fun p => v • fderiv ℝ GM p) := by
          filter_upwards [(hGM.of_le (m := 1) (by norm_num)).eventually (by simp)] with p hp
          exact fderiv_const_mul hp.differentiableAt_one _
        rw [hLoc.fderiv_eq]
        change fderiv ℝ (v • fderiv ℝ GM) (path 0) = _
        exact fderiv_const_smul (hGM.fderiv_right (m := 1)
          (by norm_num)).differentiableAt_one _
      change _ = _
      rw [hF,hF2]
      simp only [m₃,m₄,m₅,B,dm,h,h',j,j', map_smul,smul_apply,smul_eq_mul,GM]
      ring
    have hgEq (t : ℝ) : g t v = capRotationSeparation rho (path t+gap t • (v • dir)) := by
      simp [g,sampleSegment,sampleBase,chart,polarChart,path,gap,hDir]
      rfl
    have hp : ContDiffAt ℝ 2 (fun t => path t+gap t • (v • dir)) 0 :=
      hpath.add (hgap.smul contDiffAt_const)
    have hp₀ : path 0+gap 0 • (v • dir) = path 0 := by simp [hgap₀]
    have hgDiff : ContDiffAt ℝ 2 (fun t => g t v) 0 := by
      simp only [hgEq]
      have hgAt : ContDiffAt ℝ 2 (capRotationSeparation rho) (path 0+gap 0 • (v • dir)) :=
        hp₀.symm ▸ hGdiff
      exact hgAt.comp 0 hp
    have hg₀ : g 0 v = G := by rw [hgEq,hp₀,hpath₀]; exact hgBase.2
    have hgd := (hGdiff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hpath.differentiableAt (by norm_num)).hasDerivAt).add
        (((hgap.differentiableAt (by norm_num)).hasDerivAt).smul_const (v • dir))) hp₀.symm
    have hg₁ : deriv (fun t => g t v) 0 = g₁+v*g₂ := by
      simp only [hgEq]
      change deriv (capRotationSeparation rho ∘ (path + fun t => gap t • (v • dir))) 0 = _
      rw [hgd.deriv, smul_comm (deriv gap 0) v dir, map_add,map_smul,smul_eq_mul]
    have hg₂ : iteratedDeriv 2 (fun t => g t v) 0 = g₃+v*g₄+v^2*g₅ := by
      simp only [hgEq]
      rw [translated_ray_second_derivative hGdiff hpath hgap hgap₀]
      rw [smul_comm (deriv gap 0) v dir, smul_comm (iteratedDeriv 2 gap 0) v dir]
      simp only [g₃,g₄,g₅,L,dg,h,h',j,j',map_add,map_smul,add_apply,
        smul_apply,smul_eq_mul]
      ring
    obtain ⟨hU₀,hU₁,hU₂⟩ := polar_radical_preserves_quadratic_jet
      (hg₀.symm ▸ hG) hgDiff hgap hcDiff
    change U 0 v = g 0 v at hU₀
    change deriv (fun t => U t v) 0 = deriv (fun t => g t v) 0 at hU₁
    rw [hg₀] at hU₀
    rw [hg₁] at hU₁
    change iteratedDeriv 2 (fun t => U t v) 0 = _ at hU₂
    rw [hg₂] at hU₂
    have hUDiff : ContDiffAt ℝ 2 (fun t => U t v) 0 := by
      refine ((hgDiff.pow 2).add ?_).sqrt ?_
      · exact (((contDiffAt_const.mul (contDiffAt_id.pow 4)).mul (hgap.pow 2)).mul (hcDiff.pow 2))
      · simp [hg₀,hG.ne']
    have hEq : (fun t => A t s) = fun t => (4*s^2*z/(√H*√D)) * (c t v/U t v) := by
      funext t
      dsimp only [A,v]
      ring
    constructor
    · rw [hEq]
      have hDiv := ((hcDiff.differentiableAt (by norm_num)).hasDerivAt.div
        (hUDiff.differentiableAt (by norm_num)).hasDerivAt (hU₀.symm ▸ hG.ne'))
      change HasDerivAt (fun t => c t v/U t v) _ 0 at hDiv
      rw [(hDiv.const_mul _).deriv,hc₁,hc₀,hU₀,hU₁]
      dsimp only [v,q₁,q₂]
      field_simp [hG.ne',hJ]
      ring
    · rw [hEq,iteratedDeriv_const_mul_field,second_derivative_div_at_zero hcDiff hUDiff
        (hU₀.symm ▸ hG.ne'),hc₂,hc₁,hc₀,hU₀,hU₁,hU₂]
      dsimp only [v,q₃,q₄,q₅]
      field_simp [hG.ne',hJ]
      ring
  refine ⟨fun s => (hPoly s).1,?_,fun s => (hPoly s).2⟩
  rw [funext (fun s => (hPoly s).1)]
  have h3 : HasDerivAt (fun s : ℝ => z^2*q₁*s^3) (3*z^2*q₁*r^2) r := by
    convert (((hasDerivAt_id r).pow 3).const_mul (z^2*q₁)) using 1 <;> norm_num [id] <;> ring
  have h4 : HasDerivAt (fun s : ℝ => z^3*q₂*s^4) (4*z^3*q₂*r^3) r := by
    convert (((hasDerivAt_id r).pow 4).const_mul (z^3*q₂)) using 1 <;> norm_num [id] <;> ring
  exact ((h3.add h4).const_mul (4/(√H*√D))).deriv


theorem actual_polar_contact_amplitude_radius_jets
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (θ beta z r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let p₀ : LevelParameter := ((0,k),a)
    let chart := polarChart (H := H) (D := D) W x
    let G := jointSeparation rho (0,k,k)
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let A (u : ℝ) :=
      4*u^2*z*c ((p₀,θ,beta),u*z)/(√H*√D*U ((p₀,θ,beta),u*z))
    let K := 8*k*z^2*sin θ/(√H*G)
    (∀ u : ℝ, A u = K*u^3) ∧ deriv A r = 3*K*r^2 ∧ iteratedDeriv 2 A r = 6*K*r := by
  intro H D a p₀ chart G c g U A K
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  have hValue (u : ℝ) : A u = K*u^3 := by
    have hRad := hData (θ,beta) (u*z)
    have hU : U ((p₀,θ,beta),u*z) = G := hRad.2.2.2.1
    have hChart : chart ((p₀,θ,beta),u*z) =
        ((0,k,k,k),0,(u*z*cos θ/√H,u*z*sin θ/√D)) := hRad.1
    have hMixed : c ((p₀,θ,beta),u*z) = (2*D)*k*(u*z*sin θ/√D) := by
      change mixedAverage rho (chart ((p₀,θ,beta),u*z)) = _
      rw [hChart,mixed_average_at_contact hRoot hk]
    dsimp only [A,K]
    rw [hU,hMixed]
    field_simp [hG.ne',(sqrt_pos.mpr hD).ne',(sqrt_pos.mpr hH).ne']
    rw [sq_sqrt hD.le]
    field_simp [hD.ne']
    <;> ring
  refine ⟨hValue,?_⟩
  rw [funext hValue]
  constructor
  · have hPow : deriv (fun u : ℝ => u^3) r = 3*r^2 := by
      convert ((hasDerivAt_id r).pow 3).deriv using 1 <;> norm_num [id]
    rw [deriv_const_mul_field,hPow]
    ring
  · rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
    norm_num
    ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
