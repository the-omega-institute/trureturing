/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/AngularDerivatives
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Angular degrees of the derivatives in the moving polar integral. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.AngularPolynomials
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.ChartDerivatives

/-! Angular degrees of the derivatives in the moving polar integral. -/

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

open MvPolynomial

namespace ActualPolarAngularFirstJet

private theorem first_deriv_translated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p : ℝ → E} {d : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (p 0)) (hp : DifferentiableAt ℝ p 0)
    (hd : DifferentiableAt ℝ d 0) (h₀ : d 0 = 0) (v : E) (a w : ℝ) :
    deriv (fun t => w*g (p t+(a*d t) • v)) 0 =
      w*(fderiv ℝ g (p 0) (deriv p 0)+a*fderiv ℝ g (p 0) (deriv d 0 • v)) := by
  let r (t : ℝ) := p t+(a*d t) • v
  have hR : HasDerivAt r (deriv p 0+(a*deriv d 0) • v) 0 :=
    hp.hasDerivAt.add ((hd.hasDerivAt.const_mul a).smul_const v)
  have hR₀ : r 0 = p 0 := by simp [r,h₀]
  have h := ((hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hR hR₀.symm).const_mul w).deriv
  change deriv (fun t => w*g (r t)) 0 = _
  change deriv (fun t => w*g (r t)) 0 = w*fderiv ℝ g (p 0) (deriv p 0+(a*deriv d 0) • v) at h
  rw [h,← smul_smul,map_add,map_smul,smul_eq_mul]

private theorem actual_polar_first_derivative_degrees
    {rho k slope H D : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (r : ℝ) :
    ∃ (P Q R : MvPolynomial (Fin 2) ℝ),
      P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 3 ∧ R.totalDegree ≤ 1 ∧
      ∀ θ beta : ℝ,
        let chart (t : ℝ) := polarChart (H := H) (D := D) W x ((((t,k+slope*t),b t),(θ,beta)),r)
        deriv (fun t => mixedAverage rho (chart t)) 0 = eval ![cos θ,sin θ] P ∧
        deriv (fun t => energyAverage rho (chart t)) 0 = eval ![cos θ,sin θ] Q ∧
        deriv (fun t => capRotationSeparation rho (sampleSegment (chart t,1))) 0 =
          eval ![cos θ,sin θ] R := by
  let ray (t : ℝ) := (t,k+slope*t)
  let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
  let gap (t : ℝ) := (ray t).2-W t
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 := (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 := contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 1 path 0 :=
    (contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))).of_le (by norm_num)
  have hgap : ContDiffAt ℝ 1 gap 0 := (hw.sub hW).of_le (by norm_num)
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  let g := capRotationSeparation rho
  let M := fderiv ℝ (capRotationMixed rho)
  let E := fderiv ℝ (fderiv ℝ (referenceEnergy rho))
  have hM : ContDiffAt ℝ 1 M (path 0) := by
    rw [hpath₀]
    exact (cap_rotation_smooth hRho hk.ne').fderiv_right (by norm_num)
  have hE : ContDiffAt ℝ 1 E (path 0) := by
    rw [hpath₀]
    exact ((referenceSmooth_four hRho hk.ne').fderiv_right (m := 2)
      (by norm_num)).fderiv_right (by norm_num)
  have hg : DifferentiableAt ℝ g (path 0) := by
    rw [hpath₀]
    exact (cap_rotation_separation_smooth_two hRho hk).1.differentiableAt (by norm_num)
  let e₁ : CapRotation := sampleInclusion (r/√H,0)
  let e₂ : CapRotation := sampleInclusion (0,r/√D)
  have hd₂ : ContDiffAt ℝ 1 (fun t => (1/2)*gap t) 0 := contDiffAt_const.mul hgap
  have hd₃ : ContDiffAt ℝ 1 (fun t => (1/3)*gap t) 0 := contDiffAt_const.mul hgap
  obtain ⟨P,hP,hEvalP⟩ := AngularFirstJet.translated_linear_first_derivative_polynomial
    hM hpath.differentiableAt_one hd₂.differentiableAt_one (by simp [hgap₀]) e₁ e₂
  obtain ⟨Q,hQ,hEvalQ⟩ := AngularFirstJet.translated_quadratic_first_derivative_polynomial
    (weight := 1/2) hE hpath hd₃ (by simp [hgap₀]) e₁ e₂
  obtain ⟨R,hR,hEvalR⟩ := AngularFirstJet.translated_first_derivative_polynomial hg
    hpath.differentiableAt_one hgap.differentiableAt_one hgap₀ e₁ e₂
  refine ⟨P,Q,R,hP,hQ,hR,?_⟩
  intro θ beta chart
  let dir := sampleInclusion (r*cos θ/√H,r*sin θ/√D)
  have hDir : cos θ • e₁ + sin θ • e₂ = dir := by
    dsimp only [e₁,e₂,dir]
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp <;> ring
  have hAvg := actual_polar_averages_first_derivative (slope := slope) (H := H) (D := D) (b := b)
    hRho hk hW₀ hW hx₀ hx r θ beta
  let GM (p : CapRotation) := M p dir
  let GE (p : CapRotation) := E p dir dir
  have hGM : DifferentiableAt ℝ GM (path 0) := (hM.clm_apply contDiffAt_const).differentiableAt_one
  have hGE : DifferentiableAt ℝ GE (path 0) :=
    ((hE.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt_one
  have hAvg₁ : deriv (fun t => mixedAverage rho (chart t)) 0 =
      fderiv ℝ GM (path 0) (deriv path 0)+fderiv ℝ GM (path 0) (deriv gap 0 • dir)/2 := hAvg.1
  have hAvg₂ : deriv (fun t => energyAverage rho (chart t)) 0 =
      fderiv ℝ GE (path 0) (deriv path 0)/2+fderiv ℝ GE (path 0) (deriv gap 0 • dir)/6 := hAvg.2
  have hFirstM := first_deriv_translated hGM hpath.differentiableAt_one hgap.differentiableAt_one
    hgap₀ dir (1/2) 1
  have hFirstE := first_deriv_translated hGE hpath.differentiableAt_one hgap.differentiableAt_one
    hgap₀ dir (1/3) (1/2)
  have hEvalM : deriv (fun t => GM (path t+((1/2)*gap t) • dir)) 0 =
      eval ![cos θ,sin θ] P := by
    simpa only [hDir,GM] using hEvalP (cos θ) (sin θ)
  have hEvalE : deriv (fun t => (1/2)*GE (path t+((1/3)*gap t) • dir)) 0 =
      eval ![cos θ,sin θ] Q := by
    simpa only [hDir,GE] using hEvalQ (cos θ) (sin θ)
  refine ⟨?_,?_,?_⟩
  · rw [← hEvalM,hAvg₁]
    simp only [one_mul] at hFirstM
    rw [hFirstM]
    ring
  · rw [← hEvalE,hAvg₂,hFirstE]
    ring
  · simpa only [hDir,g,path,ray,gap,chart,sampleSegment,sampleBase,polarChart,one_smul,dir]
      using hEvalR (cos θ) (sin θ)


end ActualPolarAngularFirstJet

private theorem actual_polar_separation_second_derivative_degree
    {rho k slope H D r : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k)) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 2 ∧
      ∀ θ beta : ℝ,
        iteratedDeriv 2
          (fun t => capRotationSeparation rho (sampleSegment
            (polarChart (H := H) (D := D) W x ((((t,k+slope*t),b t),(θ,beta)),r),1))) 0 =
          MvPolynomial.eval ![cos θ,sin θ] P := by
  let ray (t : ℝ) : ℝ × ℝ := (t,k+slope*t)
  let q (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
  let d (t : ℝ) := (ray t).2-W t
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 :=
    (hray₀.symm ▸ hx).comp 0 hray
  have hq₀ : q 0 = (0,k,(k,k),(k,k)) := by simp [q,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 :=
    contDiff_snd.contDiffAt.comp 0 hray
  have hq : ContDiffAt ℝ 2 q 0 :=
    contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hd : ContDiffAt ℝ 2 d 0 := hw.sub hW
  have hd₀ : d 0 = 0 := by simp [d,hray₀,hW₀]
  have hg : ContDiffAt ℝ 2 (capRotationSeparation rho) (q 0) := by
    rw [hq₀]
    exact (cap_rotation_separation_smooth_two hRho hk).1
  let e₁ : CapRotation := sampleInclusion (r/√H,0)
  let e₂ : CapRotation := sampleInclusion (0,r/√D)
  obtain ⟨P,hP,hPoly⟩ := translated_ray_second_derivative_polynomial hg hq hd hd₀ e₁ e₂
  refine ⟨P,hP,?_⟩
  intro θ beta
  have hDir : (cos θ • e₁ + sin θ • e₂) =
      sampleInclusion (r*cos θ/√H,r*sin θ/√D) := by
    dsimp only [e₁,e₂]
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp <;> ring
  simpa only [hDir,q,ray,d,sampleSegment,sampleBase,polarChart,sampleDisplacement,one_smul]
    using hPoly (cos θ) (sin θ)


private theorem actual_mixed_average_integrand_second_derivative_degree
    {rho k slope H D r segment : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k)) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 3 ∧
      ∀ θ beta : ℝ,
        let chart (t : ℝ) := polarChart (H := H) (D := D) W x ((((t,k+slope*t),b t),(θ,beta)),r)
        iteratedDeriv 2
          (fun t => fderiv ℝ (capRotationMixed rho) (sampleSegment (chart t, segment))
              (sampleDisplacement (chart t, segment))) 0 =
          MvPolynomial.eval ![cos θ,sin θ] P := by
  let ray (t : ℝ) : ℝ × ℝ := (t,k+slope*t)
  let q (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
  let d (t : ℝ) := segment * ((ray t).2-W t)
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 :=
    (hray₀.symm ▸ hx).comp 0 hray
  have hq₀ : q 0 = (0,k,(k,k),(k,k)) := by simp [q,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 :=
    contDiff_snd.contDiffAt.comp 0 hray
  have hq : ContDiffAt ℝ 2 q 0 :=
    contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hd : ContDiffAt ℝ 2 d 0 := contDiffAt_const.mul (hw.sub hW)
  have hd₀ : d 0 = 0 := by simp [d,hray₀,hW₀]
  have hg : ContDiffAt ℝ 2 (fderiv ℝ (capRotationMixed rho)) (q 0) := by
    rw [hq₀]
    exact (cap_rotation_smooth hRho hk.ne').fderiv_right (by norm_num)
  let e₁ : CapRotation := sampleInclusion (r/√H,0)
  let e₂ : CapRotation := sampleInclusion (0,r/√D)
  obtain ⟨P,hP,hPoly⟩ := translated_linear_weight_second_derivative_degree hg hq hd hd₀ e₁ e₂
  refine ⟨P,hP,?_⟩
  intro θ beta chart
  have hDir : (cos θ • e₁ + sin θ • e₂) =
      sampleInclusion (r*cos θ/√H,r*sin θ/√D) := by
    dsimp only [e₁,e₂]
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp <;> ring
  simpa only [hDir,q,ray,d,sampleSegment,sampleBase,polarChart,sampleDisplacement,
    smul_smul,chart]
    using hPoly (cos θ) (sin θ)


private theorem actual_energy_average_integrand_second_derivative_degree
    {rho k slope H D r segment : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k)) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 4 ∧
      ∀ θ beta : ℝ,
        let chart (t : ℝ) := polarChart (H := H) (D := D) W x ((((t,k+slope*t),b t),(θ,beta)),r)
        iteratedDeriv 2
          (fun t => (1-segment) *
            fderiv ℝ (fderiv ℝ (referenceEnergy rho)) (sampleSegment (chart t, segment))
              (sampleDisplacement (chart t, segment)) (sampleDisplacement (chart t, segment))) 0 =
          MvPolynomial.eval ![cos θ,sin θ] P := by
  let ray (t : ℝ) : ℝ × ℝ := (t,k+slope*t)
  let q (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
  let d (t : ℝ) := segment * ((ray t).2-W t)
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 :=
    (hray₀.symm ▸ hx).comp 0 hray
  have hq₀ : q 0 = (0,k,(k,k),(k,k)) := by simp [q,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 :=
    contDiff_snd.contDiffAt.comp 0 hray
  have hq : ContDiffAt ℝ 2 q 0 :=
    contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hd : ContDiffAt ℝ 2 d 0 := contDiffAt_const.mul (hw.sub hW)
  have hd₀ : d 0 = 0 := by simp [d,hray₀,hW₀]
  have hg : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ (referenceEnergy rho))) (q 0) := by
    rw [hq₀]
    exact ((referenceSmooth_four hRho hk.ne').fderiv_right (m := 3) (by norm_num)).fderiv_right
      (by norm_num)
  let e₁ : CapRotation := sampleInclusion (r/√H,0)
  let e₂ : CapRotation := sampleInclusion (0,r/√D)
  obtain ⟨P,hP,hPoly⟩ := translated_quadratic_weight_second_derivative_degree (weight := 1-segment) hg hq hd hd₀ e₁ e₂
  refine ⟨P,hP,?_⟩
  intro θ beta chart
  have hDir : (cos θ • e₁ + sin θ • e₂) =
      sampleInclusion (r*cos θ/√H,r*sin θ/√D) := by
    dsimp only [e₁,e₂]
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp <;> ring
  simpa only [hDir,q,ray,d,sampleSegment,sampleBase,polarChart,sampleDisplacement,
    smul_smul,chart]
    using hPoly (cos θ) (sin θ)


private theorem actual_polar_averages_second_derivative_degree
    {rho k slope H D : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (r : ℝ) :
    ∃ (P Q : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ 3 ∧ Q.totalDegree ≤ 4 ∧
      ∀ θ beta : ℝ,
        let chart (t : ℝ) := polarChart (H := H) (D := D) W x ((((t,k+slope*t),b t),(θ,beta)),r)
        iteratedDeriv 2 (fun t => mixedAverage rho (chart t)) 0 =
          MvPolynomial.eval ![cos θ,sin θ] P ∧
        iteratedDeriv 2 (fun t => energyAverage rho (chart t)) 0 =
          MvPolynomial.eval ![cos θ,sin θ] Q := by
  let ray (t : ℝ) := (t,k+slope*t)
  let path (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
  let gap (t : ℝ) := (ray t).2-W t
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hx' : ContDiffAt ℝ 2 (fun t => x (ray t)) 0 := (hray₀.symm ▸ hx).comp 0 hray
  have hpath₀ : path 0 = (0,k,(k,k),(k,k)) := by simp [path,hray₀,hx₀]
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 := contDiff_snd.contDiffAt.comp 0 hray
  have hpath : ContDiffAt ℝ 2 path 0 := contDiffAt_id.prodMk (hw.prodMk (hx'.prodMk hx'))
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hgap₀ : gap 0 = 0 := by simp [gap,hray₀,hW₀]
  have hM (s : ℝ) := actual_mixed_average_integrand_second_derivative_degree
    (slope := slope) (H := H) (D := D) (r := r) (segment := s) (b := b) hRho hk hW₀ hW hx₀ hx
  have hE (s : ℝ) := actual_energy_average_integrand_second_derivative_degree
    (slope := slope) (H := H) (D := D) (r := r) (segment := s) (b := b) hRho hk hW₀ hW hx₀ hx
  obtain ⟨P₀,hP₀,hp₀⟩ := hM 0
  obtain ⟨Pₘ,hPₘ,hpₘ⟩ := hM (1/2)
  obtain ⟨P₁,hP₁,hp₁⟩ := hM 1
  obtain ⟨Q₀,hQ₀,hq₀⟩ := hE 0
  obtain ⟨Qₘ,hQₘ,hqₘ⟩ := hE (1/2)
  obtain ⟨Q₁,hQ₁,hq₁⟩ := hE 1
  let combine (A B C' : MvPolynomial (Fin 2) ℝ) := C (1/6) * (A + C 4 * B + C')
  have combineDegree {n : ℕ} {A B C' : MvPolynomial (Fin 2) ℝ}
      (hA : A.totalDegree ≤ n) (hB : B.totalDegree ≤ n) (hC : C'.totalDegree ≤ n) :
      (combine A B C').totalDegree ≤ n := by
    dsimp only [combine]
    have hScale : (C 4 * B).totalDegree ≤ n :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hB)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hA hScale)) hC)
  refine ⟨combine P₀ Pₘ P₁,combine Q₀ Qₘ Q₁,combineDegree hP₀ hPₘ hP₁,
    combineDegree hQ₀ hQₘ hQ₁,?_⟩
  intro θ beta chart
  let dir := sampleInclusion (r*cos θ/√H,r*sin θ/√D)
  let gm (p : CapRotation) := fderiv ℝ (capRotationMixed rho) p dir
  let ge (p : CapRotation) := fderiv ℝ (fderiv ℝ (referenceEnergy rho)) p dir dir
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
  have hAux (A B C' : MvPolynomial (Fin 2) ℝ)
      (g : CapRotation → ℝ) (hg : ContDiffAt ℝ 2 g (path 0)) (w₀ w₁ : ℝ)
      (h0 : iteratedDeriv 2 (fun t => (w₀+w₁*0)*g (path t+(0*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] A)
      (hm : iteratedDeriv 2 (fun t => (w₀+w₁*(1/2))*g (path t+((1/2)*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] B)
      (h1 : iteratedDeriv 2 (fun t => (w₀+w₁*1)*g (path t+(1*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] C') :
      iteratedDeriv 2 (fun t => ∫ s in (0:ℝ)..1, (w₀+w₁*s)*g (path t+(s*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] (combine A B C') := by
    rw [translated_ray_weighted_average_second_derivative_simpson hg hpath hgap hgap₀,
      h0,hm,h1]
    simp only [combine,map_add,map_mul,MvPolynomial.eval_C]
    ring
  have hConvertM (s : ℝ) (P' : MvPolynomial (Fin 2) ℝ)
      (h : iteratedDeriv 2 (fun t => fderiv ℝ (capRotationMixed rho)
          (sampleSegment (chart t,s)) (sampleDisplacement (chart t,s))) 0 =
          MvPolynomial.eval ![cos θ,sin θ] P') :
      iteratedDeriv 2 (fun t => (1+0*s)*gm (path t+(s*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] P' := by
    simpa only [zero_mul,add_zero,one_mul,gm,hSegment,hDisp] using h
  have hConvertE (s : ℝ) (Q' : MvPolynomial (Fin 2) ℝ)
      (h : iteratedDeriv 2 (fun t => (1-s)*fderiv ℝ (fderiv ℝ (referenceEnergy rho))
          (sampleSegment (chart t,s)) (sampleDisplacement (chart t,s)) (sampleDisplacement (chart t,s))) 0 =
          MvPolynomial.eval ![cos θ,sin θ] Q') :
      iteratedDeriv 2 (fun t => (1+(-1)*s)*ge (path t+(s*gap t) • dir)) 0 =
        MvPolynomial.eval ![cos θ,sin θ] Q' := by
    simpa only [ge,neg_one_mul,sub_eq_add_neg,hSegment,hDisp] using h
  constructor
  · have hEq (t : ℝ) : mixedAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+0*s)*gm (path t+(s*gap t) • dir) := by
      simp [mixedAverage,gm,hSegment,hDisp]
    simp only [hEq]
    exact hAux P₀ Pₘ P₁ gm hgm 1 0 (hConvertM 0 P₀ (hp₀ θ beta))
      (hConvertM (1/2) Pₘ (hpₘ θ beta)) (hConvertM 1 P₁ (hp₁ θ beta))
  · have hEq (t : ℝ) : energyAverage rho (chart t) =
        ∫ s in (0:ℝ)..1, (1+(-1)*s)*ge (path t+(s*gap t) • dir) := by
      unfold energyAverage ge
      simp only [hSegment,hDisp,neg_one_mul,sub_eq_add_neg]
    simp only [hEq]
    exact hAux Q₀ Qₘ Q₁ ge hge 1 (-1) (hConvertE 0 Q₀ (hq₀ θ beta))
      (hConvertE (1/2) Qₘ (hqₘ θ beta)) (hConvertE 1 Q₁ (hq₁ θ beta))


theorem actual_polar_cutoff_angular_degrees
    {rho k slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) (beta r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a →
    let ray (t : ℝ) := (t,k+slope*t)
    let gap (t : ℝ) := (ray t).2-W t
    let chart (θ t s : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),s)
    let c (θ t s : ℝ) := mixedAverage rho (chart θ t s)
    let g (θ t s : ℝ) := capRotationSeparation rho (sampleSegment (chart θ t s,1))
    let U (θ t s : ℝ) := √((g θ t s)^2+4*t^4*(gap t)^2*(c θ t s)^2)
    let F (θ t s : ℝ) := energyAverage rho (chart θ t s) -
      t^2*(2*(c θ t s)^2/(U θ t s+g θ t s))*(1-beta^2)-b t
    AngularDegree.AtMost 3 (fun θ => deriv (fun t => F θ t r) 0) ∧
    AngularDegree.AtMost 3 (fun θ => deriv (fun s => deriv (fun t => F θ t s) 0) r) ∧
    AngularDegree.AtMost 4 (fun θ => iteratedDeriv 2 (fun t => F θ t r) 0) := by
  intro H D a hb₀ ray gap chart c g U F
  obtain ⟨hRho,_,_,_,hk₀,_⟩ := moving_stationary_branch hRoot hk
  let G := jointSeparation rho (0,k,k)
  let e1 (θ : ℝ) :=
    let v := sampleInclusion (cos θ/√H,sin θ/√D)
    let p (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    (fderiv ℝ (fun u => (fderiv ℝ (fderiv ℝ (referenceEnergy rho)) u) v v) (p 0))
      (deriv p 0)/2
  let e2 (θ : ℝ) :=
    let v := sampleInclusion (cos θ/√H,sin θ/√D)
    let p (t : ℝ) : CapRotation := (t,(ray t).2,x (ray t),x (ray t))
    (fderiv ℝ (fun u => (fderiv ℝ (fderiv ℝ (referenceEnergy rho)) u) v v) (p 0))
      (deriv gap 0 • v)/6
  let m (θ : ℝ) := (2*D)*k*(sin θ/√D)
  have hFt (θ s : ℝ) : deriv (fun t => F θ t s) 0 = e1 θ*s^2+e2 θ*s^3-deriv b 0 :=
    (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ beta s hb₀).1 s
  have hFtr (θ : ℝ) :
      deriv (fun s => deriv (fun t => F θ t s) 0) r = 2*e1 θ*r+3*e2 θ*r^2 :=
    (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ beta r hb₀).2.1
  have hFtt (θ : ℝ) : iteratedDeriv 2 (fun t => F θ t r) 0 =
      iteratedDeriv 2 (fun t => energyAverage rho (chart θ t r)) 0 -
      iteratedDeriv 2 b 0 - 2*(r*m θ)^2/G*(1-beta^2) :=
    (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ beta r hb₀).2.2 r
  have hE1 (s : ℝ) :
      AngularDegree.AtMost 3 (fun θ => deriv (fun t => energyAverage rho (chart θ t s)) 0) := by
    obtain ⟨_,P,_,_,hP,_,hEval⟩ := ActualPolarAngularFirstJet.actual_polar_first_derivative_degrees
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx s
    exact ⟨P,hP,fun θ => (hEval θ beta).2.1⟩
  have hE1' (s : ℝ) : AngularDegree.AtMost 3 (fun θ => e1 θ*s^2+e2 θ*s^3) := by
    refine AngularDegree.congr (hE1 s) ?_
    intro θ
    exact (actual_polar_energy_time_then_radius_derivative
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx s θ beta).1 s
  obtain ⟨he1,he2⟩ := AngularDegree.two_powers
    (p := 2) (f := fun θ s => e1 θ*s^2+e2 θ*s^3) (a := e1) (b := e2)
    (fun _ _ => rfl) (hE1' 1) (hE1' (-1))
  have hE2 : AngularDegree.AtMost 4
      (fun θ => iteratedDeriv 2 (fun t => energyAverage rho (chart θ t r)) 0) := by
    obtain ⟨_,P,_,hP,hEval⟩ := actual_polar_averages_second_derivative_degree
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx r
    exact ⟨P,hP,fun θ => (hEval θ beta).2⟩
  have hm : AngularDegree.AtMost 1 m := by
    refine AngularDegree.congr (AngularDegree.scale AngularDegree.sine ((2*D)*k/√D)) ?_
    intro θ
    dsimp [m]
    ring
  have hCorrection : AngularDegree.AtMost 2 (fun θ => 2*(r*m θ)^2/G*(1-beta^2)) := by
    refine AngularDegree.congr (AngularDegree.scale (AngularDegree.square (AngularDegree.scale hm r)) (2/G*(1-beta^2))) ?_
    intro θ
    ring
  refine ⟨?_,?_,?_⟩
  · exact AngularDegree.congr
      (AngularDegree.sub (hE1' r) (AngularDegree.weaken (AngularDegree.constant _) (by decide)))
      (fun θ => (hFt θ r).symm)
  · refine AngularDegree.congr
      (AngularDegree.add (AngularDegree.scale he1 (2*r)) (AngularDegree.scale he2 (3*r^2))) ?_
    intro θ
    rw [hFtr]
    ring
  · exact AngularDegree.congr (AngularDegree.sub
      (AngularDegree.sub hE2 (AngularDegree.weaken (AngularDegree.constant _) (by decide)))
      (AngularDegree.weaken hCorrection (by decide))) (fun θ => (hFtt θ).symm)


theorem actual_polar_amplitude_angular_degrees
    {rho k slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) (beta z r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a →
    let ray (t : ℝ) := (t,k+slope*t)
    let gap (t : ℝ) := (ray t).2-W t
    let chart (θ t s : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,beta)),s)
    let c (θ t s : ℝ) := mixedAverage rho (chart θ t s)
    let g (θ t s : ℝ) := capRotationSeparation rho (sampleSegment (chart θ t s,1))
    let U (θ t s : ℝ) := √((g θ t s)^2+4*t^4*(gap t)^2*(c θ t s)^2)
    let A (θ t s : ℝ) := 4*s^2*z*c θ t (s*z)/(√H*√D*U θ t (s*z))
    AngularDegree.AtMost 3 (fun θ => iteratedDeriv 2 (fun t => A θ t r) 0) ∧
    AngularDegree.AtMost 2 (fun θ => deriv (fun s => deriv (fun t => A θ t s) 0) r) ∧
    AngularDegree.AtMost 1 (fun θ => deriv (fun s => A θ 0 s) r) ∧
    AngularDegree.AtMost 1 (fun θ => iteratedDeriv 2 (fun s => A θ 0 s) r) := by
  intro H D a hb₀ ray gap chart c g U A
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hray₀ : ray 0 = (0,k) := by simp [ray]
  have hray : ContDiffAt ℝ 2 ray 0 := by unfold ray; fun_prop
  have hw : ContDiffAt ℝ 2 (fun t => (ray t).2) 0 := contDiff_snd.contDiffAt.comp 0 hray
  have hgap : ContDiffAt ℝ 2 gap 0 := hw.sub hW
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  have hgBase := cap_rotation_separation_smooth_two hRho hk₀
  let m (θ : ℝ) := (2*D)*k*(sin θ/√D)
  have hm : AngularDegree.AtMost 1 m := by
    refine AngularDegree.congr (AngularDegree.scale AngularDegree.sine ((2*D)*k/√D)) ?_
    intro θ
    dsimp only [m]
    ring
  have firstC (s : ℝ) : AngularDegree.AtMost 2 (fun θ => deriv (fun t => c θ t s) 0) := by
    obtain ⟨P,_,_,hP,_,_,hEval⟩ := ActualPolarAngularFirstJet.actual_polar_first_derivative_degrees
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx s
    exact ⟨P,hP,fun θ => (hEval θ beta).1⟩
  have firstG (s : ℝ) : AngularDegree.AtMost 1 (fun θ => deriv (fun t => g θ t s) 0) := by
    obtain ⟨_,_,R,_,_,hR,hEval⟩ := ActualPolarAngularFirstJet.actual_polar_first_derivative_degrees
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx s
    exact ⟨R,hR,fun θ => (hEval θ beta).2.2⟩
  have secondC (s : ℝ) : AngularDegree.AtMost 3
      (fun θ => iteratedDeriv 2 (fun t => c θ t s) 0) := by
    obtain ⟨P,_,hP,_,hEval⟩ := actual_polar_averages_second_derivative_degree
      (slope := slope) (H := H) (D := D) (b := b) hRho hk₀ hW₀ hW hx₀ hx s
    exact ⟨P,hP,fun θ => (hEval θ beta).1⟩
  have secondG (s : ℝ) : AngularDegree.AtMost 2
      (fun θ => iteratedDeriv 2 (fun t => g θ t s) 0) := by
    obtain ⟨P,hP,hEval⟩ := actual_polar_separation_second_derivative_degree
      (slope := slope) (H := H) (D := D) (b := b) (r := s) hRho hk₀ hW₀ hW hx₀ hx
    exact ⟨P,hP,fun θ => hEval θ beta⟩
  have hSmooth (θ s : ℝ) :
      ContDiffAt ℝ 2 (fun t => c θ t s) 0 ∧ c θ 0 s = s*m θ ∧
      ContDiffAt ℝ 2 (fun t => g θ t s) 0 ∧ g θ 0 s = G := by
    let coord (t : ℝ) := (((ray t,b t),(θ,beta)),s)
    have hcoord : ContDiffAt ℝ 2 coord 0 :=
      ((hray.prodMk hb).prodMk contDiffAt_const).prodMk contDiffAt_const
    have hcoord₀ : coord 0 = ((((0,k),a),(θ,beta)),s) := by simp [coord,hray₀,hb₀]
    have hChart₀ : chart θ 0 s = ((0,k,k,k),0,(s*cos θ/√H,s*sin θ/√D)) := by
      change polarChart (H := H) (D := D) W x (coord 0) = _
      rw [hcoord₀]
      exact (hData (θ,beta) s).1
    have hChart : ContDiffAt ℝ 2 (fun t => chart θ t s) 0 := by
      have h := hcoord₀.symm ▸ polarChart_smooth_two (H := H) (D := D) (a := a)
        hW hx (θ,beta) s
      exact h.comp 0 hcoord
    have hc : ContDiffAt ℝ 2 (fun t => c θ t s) 0 := by
      let cf := mixedAverage rho ∘ polarChart (H := H) (D := D) W x
      have h : ContDiffAt ℝ 2 cf (coord 0) := hcoord₀.symm ▸ (hData (θ,beta) s).2.1
      exact h.comp 0 hcoord
    have hc₀ : c θ 0 s = s*m θ := by
      change mixedAverage rho (chart θ 0 s) = _
      rw [hChart₀,mixed_average_at_contact hRoot hk]
      dsimp only [m]
      ring
    let lift (t : ℝ) := sampleSegment (chart θ t s,1)
    have hSeg : ContDiff ℝ 2 sampleSegment := by unfold sampleSegment sampleBase; fun_prop
    have hLift : ContDiffAt ℝ 2 lift 0 :=
      hSeg.contDiffAt.comp 0 (hChart.prodMk contDiffAt_const)
    have hLift₀ : lift 0 = (0,k,(k,k),(k,k)) := by
      simp [lift,hChart₀,sampleSegment,sampleBase]
    have hgAt : ContDiffAt ℝ 2 (capRotationSeparation rho) (lift 0) := hLift₀.symm ▸ hgBase.1
    refine ⟨hc,hc₀,hgAt.comp 0 hLift,?_⟩
    change capRotationSeparation rho (lift 0) = G
    rw [hLift₀]
    exact hgBase.2
  have hQuot (s θ : ℝ) :
      deriv (fun t => c θ t s/U θ t s) 0 =
        deriv (fun t => c θ t s) 0/G-(s*m θ)*deriv (fun t => g θ t s) 0/G^2 ∧
      iteratedDeriv 2 (fun t => c θ t s/U θ t s) 0 =
        iteratedDeriv 2 (fun t => c θ t s) 0/G -
        2*deriv (fun t => c θ t s) 0*deriv (fun t => g θ t s) 0/G^2 -
        (s*m θ)*iteratedDeriv 2 (fun t => g θ t s) 0/G^2 +
        2*(s*m θ)*(deriv (fun t => g θ t s) 0)^2/G^3 := by
    obtain ⟨hc,hc₀,hg,hg₀⟩ := hSmooth θ s
    obtain ⟨hU₀,hU₁,hU₂⟩ := polar_radical_preserves_quadratic_jet
      (hg₀.symm ▸ hG) hg hgap hc
    change U θ 0 s = g θ 0 s at hU₀
    change deriv (fun t => U θ t s) 0 = _ at hU₁
    change iteratedDeriv 2 (fun t => U θ t s) 0 = _ at hU₂
    have hU : ContDiffAt ℝ 2 (fun t => U θ t s) 0 := by
      refine ((hg.pow 2).add ?_).sqrt ?_
      · exact (((contDiffAt_const.mul (contDiffAt_id.pow 4)).mul (hgap.pow 2)).mul (hc.pow 2))
      · simp [hg₀,hG.ne']
    have hu0 : U θ 0 s ≠ 0 := by rw [hU₀,hg₀]; exact hG.ne'
    refine ⟨?_,?_⟩
    · have h := ((hc.differentiableAt (by norm_num)).hasDerivAt.div
        (hU.differentiableAt (by norm_num)).hasDerivAt hu0).deriv
      change deriv (fun t => c θ t s/U θ t s) 0 = _ at h
      rw [h,hU₁,hU₀,hg₀,hc₀]
      field_simp [hG.ne']
    · rw [second_derivative_div_at_zero hc hU hu0,hU₀,hg₀,hU₁,hU₂,hc₀]
  have hScalar (θ s : ℝ) : (fun t => A θ t s) =
      (fun t => (4*s^2*z/(√H*√D))*(c θ t (s*z)/U θ t (s*z))) := by
    funext t
    dsimp only [A]
    ring
  have hAt (s : ℝ) : AngularDegree.AtMost 2 (fun θ => deriv (fun t => A θ t s) 0) := by
    have hMul := AngularDegree.mul (AngularDegree.scale hm (s*z)) (firstG (s*z))
    have hC := AngularDegree.over_const (firstC (s*z)) G
    have hP := AngularDegree.over_const hMul (G^2)
    refine AngularDegree.congr (AngularDegree.scale (AngularDegree.sub hC hP)
      (4*s^2*z/(√H*√D))) ?_
    intro θ
    rw [hScalar,deriv_const_mul_field,(hQuot (s*z) θ).1]
  have hAtt : AngularDegree.AtMost 3 (fun θ => iteratedDeriv 2 (fun t => A θ t r) 0) := by
    let s := r*z
    have h1 := AngularDegree.over_const (secondC s) G
    have h2 := AngularDegree.over_const (AngularDegree.scale
      (AngularDegree.mul (firstC s) (firstG s)) 2) (G^2)
    have h3 := AngularDegree.over_const (AngularDegree.mul (AngularDegree.scale hm s) (secondG s)) (G^2)
    have h4 := AngularDegree.over_const (AngularDegree.scale
      (AngularDegree.mul (AngularDegree.scale hm s) (AngularDegree.square (firstG s))) 2) (G^3)
    refine AngularDegree.congr (AngularDegree.scale (AngularDegree.add
      (AngularDegree.sub (AngularDegree.sub h1 h2) h3) h4) (4*r^2*z/(√H*√D))) ?_
    intro θ
    rw [hScalar,iteratedDeriv_const_mul_field,(hQuot s θ).2]
    ring
  let A3 (θ : ℝ) := (deriv (fun t => A θ t 1) 0-deriv (fun t => A θ t (-1)) 0)/2
  let A4 (θ : ℝ) := (deriv (fun t => A θ t 1) 0+deriv (fun t => A θ t (-1)) 0)/2
  have h3 : AngularDegree.AtMost 2 A3 :=
    AngularDegree.over_const (AngularDegree.sub (hAt 1) (hAt (-1))) 2
  have h4 : AngularDegree.AtMost 2 A4 :=
    AngularDegree.over_const (AngularDegree.add (hAt 1) (hAt (-1))) 2
  have hAtr : AngularDegree.AtMost 2 (fun θ =>
      deriv (fun s => deriv (fun t => A θ t s) 0) r) := by
    refine AngularDegree.congr
      (AngularDegree.add (AngularDegree.scale h3 (3*r^2)) (AngularDegree.scale h4 (4*r^3))) ?_
    intro θ
    have h := actual_polar_amplitude_derivatives (slope := slope) hRoot hk
      hW₀ hW hx₀ hx hb θ beta z r hb₀
    dsimp only [A3,A4]
    rw [h.2.1,h.1 1,h.1 (-1)]
    ring
  let K := 8*k*z^2/(√H*G)
  have hRad (θ : ℝ) :
      deriv (fun s => A θ 0 s) r = 3*(K*sin θ)*r^2 ∧
      iteratedDeriv 2 (fun s => A θ 0 s) r = 6*(K*sin θ)*r := by
    have h := actual_polar_contact_amplitude_radius_jets hRoot hk hW₀ hW hx₀ hx θ beta z r
    have hAt (s : ℝ) : A θ 0 s = (8*k*z^2*sin θ/(√H*G))*s^3 := by
      have hParam : ((ray 0,b 0),(θ,beta)) = (((0,k),a),(θ,beta)) := by simp [ray,hb₀]
      dsimp only [A,U,c,g,chart]
      rw [hParam]
      have h' := h.1 s
      dsimp only at h'
      simp only [show (0:ℝ)^4 = 0 by norm_num,mul_zero,zero_mul,add_zero] at h' ⊢
      exact h'
    have hAt' : (fun s => A θ 0 s) = fun s => (K*sin θ)*s^3 := by
      funext s
      rw [hAt]
      dsimp only [K]
      ring
    rw [hAt']
    constructor
    · have hP : HasDerivAt (fun s : ℝ => s^3) (3*r^2) r := by
        convert ((hasDerivAt_id r).pow 3) using 1 <;> first | rfl | norm_num [id]
      rw [(hP.const_mul _).deriv]
      ring
    · rw [iteratedDeriv_const_mul_field,iteratedDeriv_pow]
      norm_num
      ring
  refine ⟨hAtt,hAtr,?_,?_⟩
  · refine AngularDegree.congr (AngularDegree.scale AngularDegree.sine (3*K*r^2)) ?_
    intro θ
    rw [(hRad θ).1]
    ring
  · refine AngularDegree.congr (AngularDegree.scale AngularDegree.sine (6*K*r)) ?_
    intro θ
    rw [(hRad θ).2]
    ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
