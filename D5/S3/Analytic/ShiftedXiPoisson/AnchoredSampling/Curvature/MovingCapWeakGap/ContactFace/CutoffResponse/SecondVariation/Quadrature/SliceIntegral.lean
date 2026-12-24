/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/SliceIntegral
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The second polar variation is an integrable sum of radial derivatives. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.ChartDerivatives
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass
import Mathlib.Analysis.Calculus.Taylor

/-! The second polar variation is an integrable sum of radial derivatives. -/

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

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.AngularSign

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {K : Set X}

private theorem implicit_scalar_root_jets {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0,r 0)) (hr : ContDiffAt ℝ 2 r 0)
    (hZero : ∀ᶠ t in 𝓝 0, F (t,r t) = 0) :
    let p₀ := (0,r 0)
    let T (z : ℝ × ℝ) := fderiv ℝ F z (1,0)
    let R (z : ℝ × ℝ) := fderiv ℝ F z (0,1)
    let v := (1,deriv r 0)
    R p₀ ≠ 0 → deriv r 0 = -T p₀/(R p₀) ∧
      iteratedDeriv 2 r 0 = -(fderiv ℝ T p₀ v+fderiv ℝ R p₀ v*deriv r 0)/(R p₀) := by
  intro p₀ T R v hR
  let p (t : ℝ) := (t,r t)
  have hp : ContDiffAt ℝ 2 p 0 := contDiffAt_id.prodMk hr
  have hp₀ : p 0 = p₀ := rfl
  have hpT : Tendsto p (𝓝 0) (𝓝 p₀) := hp₀ ▸ hp.continuousAt.tendsto
  have hFirst : ∀ᶠ t in 𝓝 0, T (p t)+deriv r t*R (p t) = 0 := by
    have hDiffF : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ F z :=
      ((hF.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h => h.differentiableAt_one
    have hDiffR : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ r t :=
      ((hr.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h => h.differentiableAt_one
    filter_upwards [hpT.eventually hDiffF,hDiffR,hZero.eventually_nhds] with t hFt hRt hZ
    have hp' : HasDerivAt p (1,deriv r t) t := (hasDerivAt_id t).prodMk hRt.hasDerivAt
    have hF' := hFt.hasFDerivAt.comp_hasDerivAt t hp'
    have hZ' : HasDerivAt (F ∘ p) 0 t :=
      (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hZ
    have h := hF'.unique hZ'
    have hSplit : (1,deriv r t) = ((1,0) : ℝ × ℝ)+deriv r t • ((0,1) : ℝ × ℝ) := by simp
    rw [hSplit,map_add,map_smul,smul_eq_mul] at h
    exact h
  have hFirst₀ := hFirst.self_of_nhds
  change T p₀+deriv r 0*R p₀=0 at hFirst₀
  refine ⟨(eq_div_iff hR).2 (by linarith),?_⟩
  have hT' : ContDiffAt ℝ 1 T p₀ := hF.fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  have hR' : ContDiffAt ℝ 1 R p₀ := hF.fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  have hp' : HasDerivAt p v 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hr.differentiableAt (by norm_num)).hasDerivAt
  have hTime := hT'.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' hp₀.symm
  have hRadius := hR'.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' hp₀.symm
  have hR'cont : ContDiffAt ℝ 1 (deriv r) 0 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hr.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1:ℝ)))
  have hRDeriv := hR'cont.differentiableAt_one.hasDerivAt
  have hF'' := HasDerivAt.add hTime (HasDerivAt.mul hRDeriv hRadius)
  have hZero' : HasDerivAt (fun t => T (p t)+deriv r t*R (p t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hFirst
  have hIdent := hF''.unique hZero'
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  apply (eq_div_iff hR).2
  change fderiv ℝ T p₀ v + (deriv (deriv r) 0 * R p₀ + deriv r 0 * fderiv ℝ R p₀ v) = 0 at hIdent
  linarith only [hIdent]


/-- Second derivative of a weight on a twice differentiable moving radius. -/
private theorem second_derivative_on_radial_curve {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0,r 0)) (hr : ContDiffAt ℝ 2 r 0) :
    let p₀ := (0,r 0)
    let T (z : ℝ × ℝ) := fderiv ℝ F z (1,0)
    let R (z : ℝ × ℝ) := fderiv ℝ F z (0,1)
    let v := (1,deriv r 0)
    iteratedDeriv 2 (fun t => F (t,r t)) 0 =
      fderiv ℝ T p₀ v + fderiv ℝ R p₀ v * deriv r 0 + R p₀ * iteratedDeriv 2 r 0 := by
  intro p₀ T R v
  let p (t : ℝ) := (t,r t)
  have hp : ContDiffAt ℝ 2 p 0 := contDiffAt_id.prodMk hr
  have hp₀ : p 0 = p₀ := rfl
  have hpT : Tendsto p (𝓝 0) (𝓝 p₀) := hp₀ ▸ hp.continuousAt.tendsto
  have hFirst : deriv (F ∘ p) =ᶠ[𝓝 0] fun t => T (p t) + deriv r t * R (p t) := by
    have hF' : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ F z :=
      (hF.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
    have hr' : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ r t :=
      (hr.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
    filter_upwards [hpT.eventually hF',hr'] with t hFt hrt
    have hp' : HasDerivAt p (1,deriv r t) t := (hasDerivAt_id t).prodMk hrt.hasDerivAt
    have h := hFt.hasFDerivAt.comp_hasDerivAt t hp'
    rw [h.deriv]
    have hSplit : (1,deriv r t) = ((1,0) : ℝ × ℝ) + deriv r t • ((0,1) : ℝ × ℝ) := by simp
    rw [hSplit,map_add,map_smul,smul_eq_mul]
  have hT : ContDiffAt ℝ 1 T p₀ := hF.fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  have hR : ContDiffAt ℝ 1 R p₀ := hF.fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  have hp' : HasDerivAt p v 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hr.differentiableAt (by norm_num)).hasDerivAt
  have hTime := hT.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' hp₀.symm
  have hRadius := hR.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' hp₀.symm
  have hr' : ContDiffAt ℝ 1 (deriv r) 0 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hr.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hSecond := hTime.add (hr'.differentiableAt_one.hasDerivAt.mul hRadius)
  have hrTwo : iteratedDeriv 2 r 0 = deriv (deriv r) 0 := by
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  conv_lhs => rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (F ∘ p)) 0 = _
  rw [(hSecond.congr_of_eventuallyEq hFirst).deriv,hrTwo]
  change _ + (_*R (p 0)+_) = _
  rw [hp₀]
  ring


private theorem implicit_polar_integral_second_derivative
    {Fo amplitude : (ℝ × X) × ℝ → ℝ} {radius : ℝ × X → ℝ}
    (A : Set X) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ z ∂μ, z ∈ K)
    (hR : ∀ z ∈ K, ContDiffAt ℝ 2 radius (0,z))
    (hFo : ∀ z ∈ K, ContDiffAt ℝ 2 Fo ((0,z),radius (0,z)))
    (hAmplitude : ∀ z ∈ K, ContDiffAt ℝ 2 amplitude ((0,z),radius (0,z)))
    (hEq : ∀ z ∈ K, ∀ᶠ t : ℝ in 𝓝 0, Fo ((t,z),radius (t,z)) = 0)
    (hRad : ∀ z ∈ K, fderiv ℝ (fun v : ℝ × ℝ => Fo ((v.1,z),v.2))
      (0,radius (0,z)) (0,1) ≠ 0) :
    let x₀ (z : X) : ℝ × ℝ := (0,radius (0,z))
    let cutoff (z : X) (q : ℝ × ℝ) := Fo ((q.1,z),q.2)
    let weight (z : X) (q : ℝ × ℝ) := amplitude ((q.1,z),q.2)
    let T (z : X) (q : ℝ × ℝ) := fderiv ℝ (cutoff z) q (1,0)
    let R (z : X) (q : ℝ × ℝ) := fderiv ℝ (cutoff z) q (0,1)
    let U (z : X) (q : ℝ × ℝ) := fderiv ℝ (weight z) q (1,0)
    let V (z : X) (q : ℝ × ℝ) := fderiv ℝ (weight z) q (0,1)
    let r₁ (z : X) := -(T z (x₀ z))/(R z (x₀ z))
    let d (z : X) : ℝ × ℝ := (1,r₁ z)
    let r₂ (z : X) := -(fderiv ℝ (T z) (x₀ z) (d z)+
        fderiv ℝ (R z) (x₀ z) (d z)*r₁ z)/(R z (x₀ z))
    let I (z : X) := (if z ∈ A then 1 else -1)*(fderiv ℝ (U z) (x₀ z) (d z)+
        fderiv ℝ (V z) (x₀ z) (d z)*r₁ z+V z (x₀ z)*r₂ z)
    (iteratedDeriv 2 (fun t => ∫ z, (if z ∈ A then 1 else -1)*
        amplitude ((t,z),radius (t,z)) ∂μ) 0 = ∫ z, I z ∂μ) ∧ Integrable I μ := by
  intro x₀ cutoff weight T R U V r₁ d r₂ I
  let F (q : ℝ × X) := amplitude (q,radius q)
  have hF (z : X) (hz : z ∈ K) : ContDiffAt ℝ 2 F (0,z) :=
    (hAmplitude z hz).comp (0,z) (contDiffAt_id.prodMk (hR z hz))
  have hPoint (z : X) (hz : z ∈ K) :
      iteratedDeriv 2 (fun t => F (t,z)) 0 =
      fderiv ℝ (U z) (x₀ z) (d z)+fderiv ℝ (V z) (x₀ z) (d z)*r₁ z+V z (x₀ z)*r₂ z := by
    let lift (q : ℝ × ℝ) : (ℝ × X) × ℝ := ((q.1,z),q.2)
    have hl : ContDiffAt ℝ 2 lift (x₀ z) := by unfold lift; fun_prop
    have hC : ContDiffAt ℝ 2 (cutoff z) (x₀ z) := (hFo z hz).comp (x₀ z) hl
    have hW : ContDiffAt ℝ 2 (weight z) (x₀ z) := (hAmplitude z hz).comp (x₀ z) hl
    have hr : ContDiffAt ℝ 2 (fun t => radius (t,z)) 0 :=
      (hR z hz).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    obtain ⟨h₁,h₂⟩ := implicit_scalar_root_jets hC hr (hEq z hz) (hRad z hz)
    change deriv (fun t => radius (t,z)) 0 = r₁ z at h₁
    rw [h₁] at h₂
    change iteratedDeriv 2 (fun t => radius (t,z)) 0 = r₂ z at h₂
    have hCalc := second_derivative_on_radial_curve hW hr
    change iteratedDeriv 2 (fun t => F (t,z)) 0 =
        fderiv ℝ (U z) (x₀ z) (1,deriv (fun t => radius (t,z)) 0) +
        fderiv ℝ (V z) (x₀ z) (1,deriv (fun t => radius (t,z)) 0)*deriv (fun t => radius (t,z)) 0 +
        V z (x₀ z)*iteratedDeriv 2 (fun t => radius (t,z)) 0 at hCalc
    rw [hCalc,h₁,h₂]
  constructor
  · rw [second_derivative_compact_signed_integral_slices (F := F) A hA hK hKm hSupport hF]
    apply integral_congr_ae
    filter_upwards [hSupport] with z hz
    exact congrArg (fun v => (if z ∈ A then (1:ℝ) else -1)*v) (hPoint z hz)
  · let D (q : ℝ × X) := fderiv ℝ F q (1,0)
    let J (z : X) := fderiv ℝ D (0,z) (1,0)
    have hJ : Integrable J μ := by
      rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
      have hCont : ContinuousOn J K := by
        intro z hz
        have hD : ContDiffAt ℝ 1 D (0,z) :=
          ((hF z hz).fderiv_right (by norm_num)).clm_apply contDiffAt_const
        have hc := (hD.continuousAt_fderiv (by simp)).clm_apply
          (continuousAt_const (y := ((1,0) : ℝ × X)))
        exact (hc.comp_of_eq (by fun_prop : ContinuousAt (fun z => ((0:ℝ),z)) z) rfl).continuousWithinAt
      exact hCont.integrableOn_compact hK
    have hSgn : Measurable (fun z : X => if z ∈ A then (1:ℝ) else -1) :=
      Measurable.ite hA measurable_const measurable_const
    have hSignJ : Integrable (fun z : X => (if z ∈ A then (1:ℝ) else -1)*J z) μ := by
      apply hJ.bdd_mul (c := 1) hSgn.aestronglyMeasurable
      filter_upwards with z
      by_cases hz : z ∈ A <;> simp [hz]
    apply hSignJ.congr
    filter_upwards [hSupport] with z hz
    have hx := second_slice_derivative (hF z hz)
    change iteratedDeriv 2 (fun t => F (t,z)) 0 = J z at hx
    exact congrArg (fun v => (if z ∈ A then (1:ℝ) else -1)*v) (hx.symm.trans (hPoint z hz))

end

theorem fixed_sign_polar_mass_integrable_second_derivative_on_ray
    {rho k slope S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a → √a < S →
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let p (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
    let q (z : PolarPoint) (v : ℝ × ℝ) : PolarArguments := ((p v.1,z.1,z.2.1),v.2)
    let cutoff (z : PolarPoint) (v : ℝ × ℝ) := F (q z v)
    let weight (z : PolarPoint) (v : ℝ × ℝ) :=
      4*v.2^2*z.2.2*c (q z (v.1,v.2*z.2.2))/(√H*√D*U (q z (v.1,v.2*z.2.2)))
    let A : Set PolarPoint := {z | 0 < sin z.1}
    let d₁ (z : PolarPoint) := -(deriv (fun t => cutoff z (t,√a)) 0)/(2*√a)
    let d₂ (z : PolarPoint) := -(
      iteratedDeriv 2 (fun t => cutoff z (t,√a)) 0 +
      2*d₁ z*deriv (fun r => deriv (fun t => cutoff z (t,r)) 0) (√a) +
      2*(d₁ z)^2)/(2*√a)
    let I (z : PolarPoint) := (if z ∈ A then 1 else -1)*(
          iteratedDeriv 2 (fun t => weight z (t,√a)) 0 +
          2*d₁ z*deriv (fun r => deriv (fun t => weight z (t,r)) 0) (√a) +
          (d₁ z)^2*iteratedDeriv 2 (fun r => weight z (0,r)) (√a) +
          d₂ z*deriv (fun r => weight z (0,r)) (√a))
    (iteratedDeriv 2 (fixedSignPolarMassOnRay rho k slope S W x b) 0 =
        ∫ z, I z ∂polarUnitMeasure) ∧ Integrable I polarUnitMeasure := by
  classical
  intro H D a hb₀ hS chart c g U F p q cutoff weight A d₁ d₂ I
  let base : ℝ × ℝ := (0,√a)
  let T (z : PolarPoint) (v : ℝ × ℝ) := fderiv ℝ (cutoff z) v (1,0)
  let R (z : PolarPoint) (v : ℝ × ℝ) := fderiv ℝ (cutoff z) v (0,1)
  let P (z : PolarPoint) (v : ℝ × ℝ) := fderiv ℝ (weight z) v (1,0)
  let Q (z : PolarPoint) (v : ℝ × ℝ) := fderiv ℝ (weight z) v (0,1)
  obtain ⟨hρ,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hJ : √H*√D ≠ 0 := mul_ne_zero (sqrt_pos.mpr hH).ne' (sqrt_pos.mpr hD).ne'
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hρ hk₀.ne'
    simpa [G,movingCap] using hG
  let p₀ : LevelParameter := ((0,k),a)
  let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
  let c₁ (u : LevelParameter × PolarPoint) := c ((u.1,u.2.1,u.2.2.1),rad (u.1,u.2.1,u.2.2.1)*u.2.2.2)
  let g₁ (u : LevelParameter × PolarPoint) :=
    let r := rad (u.1,u.2.1,u.2.2.1)
    4*r^2*u.2.2.2/(√H*√D*U ((u.1,u.2.1,u.2.2.1),r*u.2.2.2))
  let Sgn (z : PolarPoint) : ℝ := if 0 < sin z.1 then 1 else -1
  let M₂ (t : ℝ) := ∫ z, Sgn z*(c₁ (p t,z)*g₁ (p t,z)) ∂polarUnitMeasure
  have hp₀ : p 0 = p₀ := by simp [p,p₀,hb₀]
  have hp : ContDiffAt ℝ 2 p 0 := by unfold p; fun_prop (disch := assumption)
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_sin.comp continuous_fst)).measurableSet
  have hK : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  change (iteratedDeriv 2 M₂ 0 = ∫ z, I z ∂polarUnitMeasure) ∧ Integrable I polarUnitMeasure
  let Fo (u : (ℝ × PolarPoint) × ℝ) : ℝ := cutoff u.1.2 (u.1.1,u.2)
  let amplitude (u : (ℝ × PolarPoint) × ℝ) : ℝ := weight u.1.2 (u.1.1,u.2)
  let radius (u : ℝ × PolarPoint) := rad (p u.1,u.2.1,u.2.2.1)
  have hrData (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      radius (0,z) = √a ∧ ContDiffAt ℝ 2 radius (0,z) ∧
      (∀ᶠ t : ℝ in 𝓝 0, Fo ((t,z),radius (t,z)) = 0) := by
    let θ := (z.1,z.2.1)
    have hInterior : √a ∈ Ioo (√a/2) S :=
      ⟨half_lt_self (sqrt_pos.mpr ha),hS⟩
    have hSmooth := (hData θ (√a)).2.2.2.2.1
    have hBase (r : ℝ) : F ((p₀,θ),r) = r^2-a := (hData θ r).2.2.2.2.2
    have hRad := smooth_radial_derivative_of_base_quadratic
      (hSmooth.differentiableAt (by norm_num)) hBase
    have hZero (r : ℝ) (hr : r ∈ Icc (√a/2) S) : F ((p₀,θ),r) = 0 ↔ r = √a := by
      rw [hBase,sub_eq_zero]
      have hrNonneg : 0 ≤ r := (by positivity : 0 ≤ √a/2).trans hr.1
      constructor
      · intro h
        have hprod : (r-√a)*(r+√a)=0 := by nlinarith only [sq_sqrt ha.le,h]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
      · rintro rfl
        exact sq_sqrt ha.le
    obtain ⟨hAtRadius,hR,hEq⟩ := smooth_unique_radial_root_two hInterior hSmooth
      (by rw [hRad]; positivity)
      (fun r _ => ((hData θ r).2.2.2.2.1).continuousAt) hZero
    have hLift : ContDiffAt ℝ 2 (fun u : ℝ × PolarPoint => (p u.1,u.2.1,u.2.2.1)) (0,z) :=
      (hp.comp (0,z) contDiffAt_fst).prodMk (by fun_prop)
    have hAt : (p 0,z.1,z.2.1) = (p₀,θ) := by rw [hp₀]
    have hRadHere : ContDiffAt ℝ 2 rad (p 0,z.1,z.2.1) := hAt.symm ▸ hR
    have hRadPath := hRadHere.comp (0,z) hLift
    refine ⟨?_,hRadPath,?_⟩
    · simpa only [radius,hp₀] using hAtRadius
    have hT : Tendsto (fun t => (p t,θ)) (𝓝 0) (𝓝 (p₀,θ)) :=
      (hp₀ ▸ hp.continuousAt.tendsto).prodMk_nhds tendsto_const_nhds
    exact (hT.eventually hEq).mono fun _ ht => ht.2.1
  have hProj (z : PolarPoint) :
      ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => q u.1.2 (u.1.1,u.2)) ((0,z),√a) := by
    dsimp only [q]
    have ht : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => u.1.1) ((0,z),√a) := by fun_prop
    have hAngle : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => (u.1.2.1,u.1.2.2.1))
        ((0,z),√a) := by fun_prop
    have hr : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => u.2) ((0,z),√a) := contDiffAt_snd
    exact ((hp.comp ((0,z),√a) ht).prodMk hAngle).prodMk hr
  have hFo (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      ContDiffAt ℝ 2 Fo ((0,z),radius (0,z)) := by
    rw [(hrData z hz).1]
    have hf : ContDiffAt ℝ 2 F (q z (0,√a)) := by
      simpa only [q,hp₀] using (hData (z.1,z.2.1) (√a)).2.2.2.2.1
    exact hf.comp ((0,z),√a) (hProj z)
  have hWeight (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      ContDiffAt ℝ 2 amplitude ((0,z),radius (0,z)) := by
    rw [(hrData z hz).1]
    let j (u : (ℝ × PolarPoint) × ℝ) := q u.1.2 (u.1.1,u.2*u.1.2.2.2)
    have hj : ContDiffAt ℝ 2 j ((0,z),√a) := by
      dsimp only [j,q]
      have ht : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => u.1.1)
          ((0,z),√a) := by fun_prop
      have hAngle : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => (u.1.2.1,u.1.2.2.1))
          ((0,z),√a) := by fun_prop
      have hr : ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => u.2*u.1.2.2.2)
          ((0,z),√a) := by fun_prop
      exact ((hp.comp ((0,z),√a) ht).prodMk hAngle).prodMk hr
    have hAt : j ((0,z),√a) = ((p₀,z.1,z.2.1),√a*z.2.2) := by simp [j,q,hp₀]
    have h := hData (z.1,z.2.1) (√a*z.2.2)
    have hc : ContDiffAt ℝ 2 (c ∘ j) ((0,z),√a) :=
      (hAt.symm ▸ h.2.1).comp _ hj
    have hU : ContDiffAt ℝ 2 (U ∘ j) ((0,z),√a) :=
      (hAt.symm ▸ h.2.2.1).comp _ hj
    have hU₀ : (U ∘ j) ((0,z),√a) = G := by
      rw [Function.comp_apply,hAt]
      exact h.2.2.2.1
    change ContDiffAt ℝ 2
      (fun u : (ℝ × PolarPoint) × ℝ =>
        4*u.2^2*u.1.2.2.2*(c ∘ j) u/(√H*√D*(U ∘ j) u)) ((0,z),√a)
    exact ((show ContDiffAt ℝ 2 (fun u : (ℝ × PolarPoint) × ℝ => 4*u.2^2*u.1.2.2.2)
      ((0,z),√a) from by fun_prop).mul hc).div (contDiffAt_const.mul hU)
        (by rw [hU₀]; exact mul_ne_zero hJ hG.ne')
  have hR (z : PolarPoint) (hz : z ∈ polarUnitBox) : R z base = 2*√a := by
    have hRootSlice : ∀ r, cutoff z (0,r) = r^2-a := by
      intro r
      simpa only [cutoff,q,hp₀] using (hData (z.1,z.2.1) r).2.2.2.2.2
    have hSlice : ContDiffAt ℝ 2 (cutoff z) base := by
      have hZ : ContDiffAt ℝ 2 Fo ((0,z),√a) := (hrData z hz).1 ▸ hFo z hz
      have hl : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => ((v.1,z),v.2)) base := by fun_prop
      exact hZ.comp base hl
    exact smooth_radial_derivative_of_base_quadratic
      (hSlice.differentiableAt (by norm_num)) hRootSlice
  have hCalc := implicit_polar_integral_second_derivative (Fo := Fo)
    (amplitude := amplitude) (radius := radius) (μ := polarUnitMeasure) A hA
    hK hK.measurableSet polarUnitMeasure_ae_mem (fun z hz => (hrData z hz).2.1)
    hFo hWeight (fun z hz => (hrData z hz).2.2)
    (fun z hz => by change R z (0,radius (0,z)) ≠ 0; rw [(hrData z hz).1,show (0,√a) = base from rfl,hR z hz]; positivity)
  have hFun : M₂ = fun t => ∫ z, (if z ∈ A then 1 else -1) *
      amplitude ((t,z),radius (t,z)) ∂polarUnitMeasure := by
    funext t
    apply integral_congr_ae
    filter_upwards with z
    have hSign : Sgn z = (if z ∈ A then 1 else -1) := by
      change (if 0 < sin z.1 then (1:ℝ) else -1) = (if z ∈ A then 1 else -1)
      by_cases hz : z ∈ A <;> simp [A] at hz ⊢ <;> simp [hz]
    rw [hSign]
    dsimp [amplitude,weight,q,c₁,g₁,radius]
    ring
  let oldBase (z : PolarPoint) : ℝ × ℝ := (0,radius (0,z))
  let oldSpeed (z : PolarPoint) := -T z (oldBase z)/R z (oldBase z)
  let oldDir (z : PolarPoint) : ℝ × ℝ := (1,oldSpeed z)
  let oldAccel (z : PolarPoint) := -(fderiv ℝ (T z) (oldBase z) (oldDir z) +
    fderiv ℝ (R z) (oldBase z) (oldDir z)*oldSpeed z)/(R z (oldBase z))
  let old (z : PolarPoint) := (if z ∈ A then 1 else -1)*(
    fderiv ℝ (P z) (oldBase z) (oldDir z)+
    fderiv ℝ (Q z) (oldBase z) (oldDir z)*oldSpeed z+
    Q z (oldBase z)*oldAccel z)
  have hCalc₁ : iteratedDeriv 2 M₂ 0 = ∫ z, old z ∂polarUnitMeasure := by
    rw [hFun]
    exact hCalc.1
  have hCalc₂ : Integrable old polarUnitMeasure := hCalc.2
  have hPoint : old =ᵐ[polarUnitMeasure] I := by
    filter_upwards [polarUnitMeasure_ae_mem] with z hz
    dsimp only [old,oldBase,oldSpeed,oldDir,oldAccel,I]
    rw [(hrData z hz).1]
    change ((if z ∈ A then 1 else -1):ℝ) *
      (fderiv ℝ (P z) base (1,-T z base/R z base) +
       fderiv ℝ (Q z) base (1,-T z base/R z base)*(-T z base/R z base) +
       Q z base * (-(fderiv ℝ (T z) base (1,-T z base/R z base) +
         fderiv ℝ (R z) base (1,-T z base/R z base)*(-T z base/R z base))/(R z base))) = _
    rw [hR z hz]
    have hLift : ContDiffAt ℝ 2 (fun v : ℝ × ℝ => ((v.1,z),v.2)) base := by fun_prop
    have hFoAt : ContDiffAt ℝ 2 Fo ((0,z),√a) := (hrData z hz).1 ▸ hFo z hz
    have hWeightAt : ContDiffAt ℝ 2 amplitude ((0,z),√a) := (hrData z hz).1 ▸ hWeight z hz
    have hCut : ContDiffAt ℝ 2 (cutoff z) (0,√a) := by
      change ContDiffAt ℝ 2 (Fo ∘ (fun v : ℝ × ℝ => ((v.1,z),v.2))) base
      exact hFoAt.comp base hLift
    have hAmp : ContDiffAt ℝ 2 (weight z) (0,√a) := by
      change ContDiffAt ℝ 2 (amplitude ∘ (fun v : ℝ × ℝ => ((v.1,z),v.2))) base
      exact hWeightAt.comp base hLift
    have hRootSlice (r : ℝ) : cutoff z (0,r) = r^2-a := by
      simpa only [cutoff,q,hp₀] using (hData (z.1,z.2.1) r).2.2.2.2.2
    have hrr : iteratedDeriv 2 (fun r => cutoff z (0,r)) (√a) = 2 := by
      rw [funext hRootSlice]
      rw [iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const,iteratedDeriv_pow]
      norm_num [iteratedDeriv_const]
    obtain ⟨hFtt,hFtr,_,hFrr⟩ := polar_coordinate_hessian_slices hCut
    obtain ⟨hAtt,hAtr,hAr,hArr⟩ := polar_coordinate_hessian_slices hAmp
    have hd₁ : d₁ z = -T z base/(2*√a) := by
      dsimp only [d₁,T,base]
      rw [partial_deriv_time (hCut.differentiableAt (by norm_num))]
    let Jf := fderiv ℝ (fderiv ℝ (cutoff z)) base
    let Ja := fderiv ℝ (fderiv ℝ (weight z)) base
    have liftPart (B : ℝ × ℝ → ℝ) (e v : ℝ × ℝ) (hB : ContDiffAt ℝ 2 B base) :
        fderiv ℝ (fun p => fderiv ℝ B p e) base v =
          fderiv ℝ (fderiv ℝ B) base v e := by
      rw [fderiv_clm_apply (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
        (differentiableAt_const e)]
      simp
    have hSymF : Jf (1,0) (0,1) = Jf (0,1) (1,0) :=
      (hCut.isSymmSndFDerivAt (by simp)).eq _ _
    have hSymA : Ja (1,0) (0,1) = Ja (0,1) (1,0) :=
      (hAmp.isSymmSndFDerivAt (by simp)).eq _ _
    dsimp only [T,R,P,Q]
    rw [liftPart _ _ _ hCut,liftPart _ _ _ hCut,liftPart _ _ _ hAmp,liftPart _ _ _ hAmp]
    set u := -T z base/(2*√a)
    have hVec : ((1,u) : ℝ × ℝ) = (1,0)+u • (0,1) := by simp
    rw [hVec]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    change _ = _ at hFtt hFtr hFrr hAtt hAtr hAr hArr
    rw [show (fderiv ℝ (fderiv ℝ (cutoff z)) base) = Jf by rfl,
      show (fderiv ℝ (fderiv ℝ (weight z)) base) = Ja by rfl,hSymF,hSymA]
    dsimp only [d₂]
    rw [hd₁,hFtt,hFtr,hAtt,hAtr,hAr,hArr]
    rw [hrr] at hFrr
    change (2:ℝ) = Jf (0,1) (0,1) at hFrr
    rw [← hFrr]
    ring
  exact ⟨hCalc₁.trans (integral_congr_ae hPoint),hCalc₂.congr hPoint⟩


theorem actual_polar_second_integrand_auxiliary_powers
    {rho k slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hb : ContDiffAt ℝ 2 b 0) (θ : ℝ) :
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

    let r := √a
    let chart (β t s : ℝ) := polarChart (H := H) (D := D) W x (((ray t,b t),(θ,β)),s)
    let c (β t s : ℝ) := mixedAverage rho (chart β t s)
    let g (β t s : ℝ) := capRotationSeparation rho (sampleSegment (chart β t s,1))
    let U (β t s : ℝ) := √((g β t s)^2+4*t^4*(gap t)^2*(c β t s)^2)
    let F (β t s : ℝ) := energyAverage rho (chart β t s) -
      t^2*(2*(c β t s)^2/(U β t s+g β t s))*(1-β^2)-b t
    let A (β z t s : ℝ) := 4*s^2*z*c β t (s*z)/(√H*√D*U β t (s*z))
    let d₁ (β : ℝ) := -(deriv (fun t => F β t r) 0)/(2*r)
    let d₂ (β : ℝ) := -(
      iteratedDeriv 2 (fun t => F β t r) 0 +
      2*d₁ β*deriv (fun s => deriv (fun t => F β t s) 0) r +
      2*(d₁ β)^2)/(2*r)
    let I (β z : ℝ) :=
      iteratedDeriv 2 (fun t => A β z t r) 0 +
      2*d₁ β*deriv (fun s => deriv (fun t => A β z t s) 0) r +
      (d₁ β)^2*iteratedDeriv 2 (fun s => A β z 0 s) r +
      d₂ β*deriv (fun s => A β z 0 s) r
    ∃ c₂ c₃ c₄ d₂' : ℝ, ∀ β z : ℝ,
      I β z = (c₂+d₂'*β^2)*z^2+c₃*z^3+c₄*z^4 := by
  intro H D a hb₀ ray path gap dir G m₀ dm m₁ m₂ dg g₁ g₂ B L h h' j j' m₃ m₄ m₅ g₃ g₄ g₅
    q₁ q₂ q₃ q₄ q₅ r chart c g U F A d₁ d₂ I
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := sqrt_pos.mpr ha
  let K := 8*k*sin θ/(√H*G)
  let L' := 4/(√H*√D)
  let C := 2*(r*m₀)^2/G
  have hCutFirst (β : ℝ) : deriv (fun t => F β t r) 0 = deriv (fun t => F 0 t r) 0 := by
    have hβ := (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ β r hb₀).1 r
    have h0 := (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ 0 r hb₀).1 r
    exact hβ.trans h0.symm
  have hCutMixed (β : ℝ) :
      deriv (fun s => deriv (fun t => F β t s) 0) r =
      deriv (fun s => deriv (fun t => F 0 t s) 0) r := by
    have hβ := (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ β r hb₀).2.1
    have h0 := (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ 0 r hb₀).2.1
    exact hβ.trans h0.symm
  have hCutSecond (β : ℝ) : iteratedDeriv 2 (fun t => F β t r) 0 =
      iteratedDeriv 2 (fun t => F 0 t r) 0+C*β^2 := by
    rw [(actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ β r hb₀).2.2 r,
      (actual_polar_cutoff_time_and_mixed_slices (slope := slope)
      hRoot hk hW₀ hW hx₀ hx hb θ 0 r hb₀).2.2 r]
    change iteratedDeriv 2 (fun t => energyAverage rho (chart β t r)) 0 -
      iteratedDeriv 2 b 0 - C*(1-β^2) =
      iteratedDeriv 2 (fun t => energyAverage rho (chart 0 t r)) 0 -
      iteratedDeriv 2 b 0 - C*(1-(0:ℝ)^2)+C*β^2
    have hEnergy : (fun t => energyAverage rho (chart β t r)) =
        (fun t => energyAverage rho (chart 0 t r)) := rfl
    rw [hEnergy]
    ring
  have hd₁ (β : ℝ) : d₁ β = d₁ 0 := by
    dsimp only [d₁]
    rw [hCutFirst β]
  have hd₂ (β : ℝ) : d₂ β = d₂ 0-C/(2*r)*β^2 := by
    dsimp only [d₂]
    rw [hd₁ β,hCutSecond β,hCutMixed β]
    ring
  refine ⟨L'*q₃*r^3+2*d₁ 0*L'*3*q₁*r^2+(d₁ 0)^2*6*K*r+d₂ 0*3*K*r^2,
    L'*q₄*r^4+2*d₁ 0*L'*4*q₂*r^3,L'*q₅*r^5,-C/(2*r)*3*K*r^2,?_⟩
  intro β z
  have hTA := actual_polar_amplitude_derivatives (slope := slope)
    hRoot hk hW₀ hW hx₀ hx hb θ β z r hb₀
  have hAtt : iteratedDeriv 2 (fun t => A β z t r) 0 =
      L'*(z^2*q₃*r^3+z^3*q₄*r^4+z^4*q₅*r^5) := hTA.2.2 r
  have hAtr : deriv (fun s => deriv (fun t => A β z t s) 0) r =
      L'*(3*z^2*q₁*r^2+4*z^3*q₂*r^3) := hTA.2.1
  have hRA := actual_polar_contact_amplitude_radius_jets
    hRoot hk hW₀ hW hx₀ hx θ β z r
  have hAtContact (s : ℝ) : A β z 0 s = (8*k*z^2*sin θ/(√H*G))*s^3 := by
    have hParam : ((ray 0,b 0),(θ,β)) = (((0,k),a),(θ,β)) := by simp [ray,hb₀]
    dsimp only [A,U,c,g,chart]
    rw [hParam]
    simp only [show (0:ℝ)^4 = 0 by norm_num,mul_zero,zero_mul,add_zero]
    have h := hRA.1 s
    dsimp only at h
    simp only [show (0:ℝ)^4 = 0 by norm_num,mul_zero,zero_mul,add_zero] at h
    exact h
  have hAtContact' : (fun s => A β z 0 s) = fun s => (8*k*z^2*sin θ/(√H*G))*s^3 :=
    funext hAtContact
  have hAr : deriv (fun s => A β z 0 s) r = 3*K*z^2*r^2 := by
    rw [hAtContact']
    have hP : HasDerivAt (fun s : ℝ => s^3) (3*r^2) r := by
      convert ((hasDerivAt_id r).pow 3) using 1 <;> first | rfl | norm_num [id]
    rw [(hP.const_mul _).deriv]
    dsimp only [K]
    ring
  have hArr : iteratedDeriv 2 (fun s => A β z 0 s) r = 6*K*z^2*r := by
    rw [hAtContact',iteratedDeriv_const_mul_field,iteratedDeriv_pow]
    norm_num
    dsimp only [K]
    ring
  dsimp only [I]
  rw [hAtt,hAtr,hAr,hArr,hd₂ β,hd₁ β]
  ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
