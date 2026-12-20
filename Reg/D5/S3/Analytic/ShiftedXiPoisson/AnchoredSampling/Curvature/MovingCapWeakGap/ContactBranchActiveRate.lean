import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the finite-scale active contact volume estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit SignedDirectionGain
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchUniformProfile MovingCapWeakGap.ContactBranchDisagreementCoefficient
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
      ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
      let score (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let value (p : ℝ × ℝ) := sInf (score p '' cappedUnitDirections)
      let H := 5*anchorScaleCoefficient rho 1
      let D := radialCoefficient rho rho 1
      let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
      let G := jointSeparation rho (0,k,k)
      ∃ (W : ℝ → ℝ) (C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
        (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∃ y ∈ cappedUnitDirections, score p y = value p ∧
            ∀ z ∈ cappedUnitDirections, score p z = value p →
              (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        ∀ {t d s : ℝ}, 0 < t → t < δ → 0 < d → d < δ → 0 < s → s ≤ d →
          let w := W t-d
          ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
            score (t,w) y = value (t,w) →
            let ell := d/s
            let E := branchDisagreementEvent rho w (s^2) y.2 t
            ell*|(volume E).toReal/(t*s^3)-contactProfileMass H D k G (-ell)| ≤ C*(t+d+s)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨W,_,_,hW₀,hW,_,_,hOpt,_⟩ := law hRoot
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

noncomputable def activeVolumeRateFamily :
    Registration arena (type_of% @active_finite_scale_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@active_finite_scale_comparison, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def activeVolumeRateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@active_finite_scale_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate.active_finite_scale_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate.activeVolumeRateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨activeVolumeRateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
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

private noncomputable def centeredArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
      ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
      let score (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
        readH (capAt rho p,p.1^5,y.1,y.2)
      let value (p : ℝ × ℝ) := sInf (score p '' cappedUnitDirections)
      let H := 5*anchorScaleCoefficient rho 1
      let D := radialCoefficient rho rho 1
      let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
      let G := jointSeparation rho (0,k,k)
      ∃ (W : ℝ → ℝ) (C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
        (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∃ y ∈ cappedUnitDirections, score p y = value p ∧
            ∀ z ∈ cappedUnitDirections, score p z = value p →
              z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        ∀ {t s w : ℝ}, 0 < t → t < δ → 0 < s → s < δ → |w-k| < δ →
          let L := (w-W t)/s;
          -1 ≤ L → ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
            score (t,w) y = value (t,w) →
            let E := branchDisagreementEvent rho w (s^2) y.2 t;
            |(volume E).toReal/(t*s^3)-contactProfileMass H D k G L| ≤ C*(t+s+|w-k|)

private theorem centeredZeroRejected : ¬ centeredArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨W,_,_,hW₀,hW,_,_,hOpt,_⟩ := law hRoot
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
  have hEq : u.2 = 1 := (hShared (u,gapDirection) hu hZero).2.mpr (le_refl (W t))
  norm_num [u] at hEq

noncomputable def centeredVolumeRateFamily :
    Registration centeredArena (type_of% @centered_finite_scale_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_finite_scale_comparison, zeroReadout, centeredZeroRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity centeredArena.Law
    actual zeroReadout centeredZeroRejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def centeredVolumeRateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_finite_scale_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate.centered_finite_scale_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate.centeredVolumeRateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨centeredArena⟩
  objectArena := .source ⟨centeredArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centeredArena ⟨centeredVolumeRateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
