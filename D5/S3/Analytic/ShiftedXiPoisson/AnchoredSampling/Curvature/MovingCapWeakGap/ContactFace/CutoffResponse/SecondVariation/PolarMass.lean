/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/PolarMass
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A twice differentiable signed polar integral approximates the zero-cutoff mass. -/

import Mathlib.Analysis.Calculus.Taylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.AngularSign

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.AngularSign

section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass

noncomputable section

/-- The polar mass on a ray with the sign of the mixed weight fixed at contact. -/
noncomputable def fixedSignPolarMassOnRay (rho k slope S : ℝ) (W : ℝ → ℝ)
    (x : ℝ × ℝ → ℝ × ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := H*D/(H+D)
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
  let p (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
  ∫ z, (if 0 < sin z.1 then 1 else -1)*(c₁ (p t,z)*g₁ (p t,z)) ∂polarUnitMeasure

theorem actual_polar_mass_smooth_approximation
    {rho k slope speed S : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0) (hW' : HasDerivAt W speed 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hb : ContDiffAt ℝ 2 b 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    b 0 = a → √a < S →
    let M (t : ℝ) := actualPolarMass rho S W x ((t,k+slope*t),b t)
    let M₂ := fixedSignPolarMassOnRay rho k slope S W x b
    ContDiffAt ℝ 2 M₂ 0 ∧
      Tendsto (fun t : ℝ => (M t-M₂ t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  intro H D a hb₀ hS M M₂
  obtain ⟨hρ,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hJ : √H*√D ≠ 0 := mul_ne_zero (sqrt_pos.mpr hH).ne' (sqrt_pos.mpr hD).ne'
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hρ hk₀.ne'
    simpa [G,movingCap] using hG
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
  let p (t : ℝ) : LevelParameter := ((t,k+slope*t),b t)
  let A : Set PolarPoint := {z | 0 < sin z.1}
  let Sgn (z : PolarPoint) : ℝ := if 0 < sin z.1 then 1 else -1
  have hM₂ (t : ℝ) : M₂ t =
      ∫ z, Sgn z*(c₁ (p t,z)*g₁ (p t,z)) ∂polarUnitMeasure := rfl
  have hp₀ : p 0 = p₀ := by simp [p,p₀,hb₀]
  have hp : ContDiffAt ℝ 2 p 0 := by unfold p; fun_prop (disch := assumption)
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_sin.comp continuous_fst)).measurableSet
  have hK : IsCompact polarUnitBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hData := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx
  have hFactors : ∀ z ∈ polarUnitBox,
      rad (p₀,z.1,z.2.1) = √a ∧ ContDiffAt ℝ 2 c₁ (p₀,z) ∧
        ContDiffAt ℝ 2 g₁ (p₀,z) :=
    fixed_interval_polar_factors_at_contact_two ha hS hJ
      (fun z _ r _ => (hData z r).2.2.2.2.1)
      (fun z _ r => (hData z r).2.2.2.2.2)
      (fun z _ r _ => (hData z r).2.1)
      (fun z _ r _ => by
        have hAt : U ((p₀,z),r) = G := (hData z r).2.2.2.1
        exact ⟨(hData z r).2.2.1, hAt.symm ▸ hG.ne'⟩)
  have hPair (z : PolarPoint) (hz : z ∈ polarUnitBox) :
      ContDiffAt ℝ 2 c₁ (p₀,z) ∧ ContDiffAt ℝ 2 g₁ (p₀,z) := (hFactors z hz).2
  have hSmooth := contDiffAt_two_compact_signed_integral (μ := polarUnitMeasure)
    (F := fun u : LevelParameter × PolarPoint => c₁ u*g₁ u)
    A hA hK hK.measurableSet polarUnitMeasure_ae_mem
    (fun z hz => (hPair z hz).1.mul (hPair z hz).2)
  refine ⟨?_,?_⟩
  · rw [← hp₀] at hSmooth
    rw [funext hM₂]
    exact hSmooth.comp 0 hp
  have hW₁ : ContDiffAt ℝ 1 W 0 := hW.of_le (by norm_num)
  have hx₁ : ContDiffAt ℝ 1 x (0,k) := hx.of_le (by norm_num)
  have hB₁ : ContDiffAt ℝ 1 b 0 := hb.of_le (by norm_num)
  have hLoss := actual_polar_sign_loss_on_ray (slope := slope)
    hRoot hk hW₀ hW₁ hW' hx₀ hx.continuousAt hStat hB₁ hb₀ hS
  have hpT : Tendsto p (𝓝[>] 0) (𝓝 p₀) :=
    (hp₀ ▸ hp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hAbs := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW₁ hx₀ hx₁ hS).2.1
  have hNear : ∀ᶠ q in 𝓝 p₀, ∀ z ∈ polarUnitBox,
      ContDiffAt ℝ 2 (fun u : LevelParameter × PolarPoint => c₁ u*g₁ u) (q,z) :=
    hK.eventually_forall_of_forall_eventually (fun z hz =>
      ((hPair z hz).1.mul (hPair z hz).2).eventually (by norm_num))
  have hSigned : ∀ᶠ q in 𝓝 p₀,
      Integrable (fun z => Sgn z*(c₁ (q,z)*g₁ (q,z))) polarUnitMeasure := by
    filter_upwards [hNear] with q hq
    have hProd : Integrable (fun z => c₁ (q,z)*g₁ (q,z)) polarUnitMeasure := by
      rw [← Measure.restrict_eq_self_of_ae_mem polarUnitMeasure_ae_mem]
      exact (show ContinuousOn (fun z => c₁ (q,z)*g₁ (q,z)) polarUnitBox from
        fun z hz => ((hq z hz).continuousAt.comp_of_eq
          (by fun_prop : ContinuousAt (fun y => (q,y)) z) rfl).continuousWithinAt).integrableOn_compact hK
    have hSgn : (fun z => Sgn z*(c₁ (q,z)*g₁ (q,z))) =
        A.indicator (fun z => c₁ (q,z)*g₁ (q,z)) -
          Aᶜ.indicator (fun z => c₁ (q,z)*g₁ (q,z)) := by
      funext z
      by_cases hz : z ∈ A <;> simp [Sgn,show (0 < sin z.1) ↔ z ∈ A from Iff.rfl,hz]
    rw [hSgn]
    exact (hProd.indicator hA).sub (hProd.indicator hA.compl)
  apply hLoss.congr'
  filter_upwards [hpT.eventually hAbs,hpT.eventually hSigned] with t hAbs' hSigned'
  congr 1
  change (∫ z, (|c₁ (p t,z)|-Sgn z*c₁ (p t,z))*g₁ (p t,z) ∂polarUnitMeasure) =
    (∫ z, |c₁ (p t,z)| * g₁ (p t,z) ∂polarUnitMeasure) - M₂ t
  rw [hM₂,← integral_sub hAbs' hSigned']
  congr 1
  funext z
  ring
end
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarMass
