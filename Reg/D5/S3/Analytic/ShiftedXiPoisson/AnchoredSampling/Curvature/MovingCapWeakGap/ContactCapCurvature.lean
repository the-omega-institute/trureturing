import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the moving-cap Hessian curvature jump. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open ContinuousLinearMap
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let H (t w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho (t,w),t^5,y.1,y.2)
    let Q (t w : ℝ) := sInf (H t w '' cappedUnitDirections)
    let F := movingJointProfile rho
    ∃ (W : ℝ → ℝ) (s : ℝ × ℝ → ℝ × ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), movingGradient rho (p,s p) = 0) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p.1 p.2 y = Q p.1 p.2 ∧
          ∀ z ∈ cappedUnitDirections, H p.1 p.2 z = Q p.1 p.2 →
            (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      let J (t : ℝ) :=
        let w := W t
        let B := fderiv ℝ (fderiv ℝ F) (t,w,s (t,w))
        let v := fderiv ℝ s (t,w) (0,1)
        let a := B (0,0,1,0) (0,0,1,0)
        let b := B (0,0,1,0) (0,0,0,1)
        let c := B (0,0,0,1) (0,0,0,1)
        (a*c-b^2)/(a+2*b+c)*(v.1-v.2)^2
      Tendsto J (𝓝 0) (𝓝 (10*A*D/(5*A+D))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ L R : ℝ,
          HasDerivWithinAt (deriv (Q t)) L (Iic (W t)) (W t) ∧
          HasDerivWithinAt (deriv (Q t)) R (Ici (W t)) (W t) ∧
          L-R = t^2*J t ∧ 0 < L-R ∧ ¬ DifferentiableAt ℝ (deriv (Q t)) (W t)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨W,_,hW₀,hW,_,_,_,hOpt,_,_⟩ := law hRoot
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  change W 0 = k at hW₀
  have hWtend : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [← hW₀]
    exact hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => (t,W t)) (𝓝[>] 0) (𝓝 (0,k)) :=
    htend.prodMk_nhds hWtend
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hAttained⟩ := (hPos.and (hp.eventually hOpt)).exists
  obtain ⟨_,_,_,hShared⟩ := hAttained ht
  let u : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u],by norm_num [u],by norm_num [u]⟩,gap_direction_unit⟩
  have hZero :
      zeroReadout.readout () () (capAt rho (t,W t),t^5,u,gapDirection) =
        sInf ((fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,W t),t^5,z.1,z.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const,csInf_singleton]
  have hEq : u.2 = 1 := (hShared (u,gapDirection) hu hZero).mpr (le_refl (W t))
  norm_num [u] at hEq

noncomputable def movingContactCapCurvatureFamily :
    Registration arena (type_of% @moving_cap_curvature_jump_at_contact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_curvature_jump_at_contact, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactCapCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_curvature_jump_at_contact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature.moving_cap_curvature_jump_at_contact.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature.movingContactCapCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactCapCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private noncomputable def multiplierRateArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho k : ℝ}, anchorRadialNumerator rho = 0 →
      k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹) →
      let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
      ∃ (W : ℝ → ℝ) (C δ : ℝ),
        W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
        ∀ t d : ℝ, 0 < t → t < δ → 0 < d → d < δ →
          let w := W t-d
          (∃ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w)) ∧
          ∀ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) →
            y.1.2 = 1 ∧
            |(movingGradient rho ((t,w),scaledDepth t y.1)).2/d -
              10*anchorScaleCoefficient rho 1*radialCoefficient rho rho 1 /
                (5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1)| ≤ C*(t+d)

private theorem multiplier_rate_zero_rejected : ¬ multiplierRateArena.Law zeroReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨W,_,δ,_,_,_,hδ,hAll⟩ := law hRoot rfl
  let t := δ/2
  let u : ℝ × ℝ := (1/4,1/2)
  have ht : 0 < t := half_pos hδ
  have htδ : t < δ := half_lt_self hδ
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u],by norm_num [u],by norm_num [u]⟩,gap_direction_unit⟩
  have hAll' := (hAll t t ht htδ ht htδ).2 (u,gapDirection) hu
  have hEq : (0:ℝ) = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) := by
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const,csInf_singleton]
  have hBad := (hAll' hEq).1
  norm_num [u] at hBad

noncomputable def movingContactMultiplierRateFamily :
    Registration multiplierRateArena (type_of% @moving_cap_active_multiplier_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_active_multiplier_rate, zeroReadout, multiplier_rate_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity multiplierRateArena.Law
    actual zeroReadout multiplier_rate_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def movingContactMultiplierRateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_active_multiplier_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature.moving_cap_active_multiplier_rate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature.movingContactMultiplierRateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨multiplierRateArena⟩
  objectArena := .source ⟨multiplierRateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source multiplierRateArena ⟨movingContactMultiplierRateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
