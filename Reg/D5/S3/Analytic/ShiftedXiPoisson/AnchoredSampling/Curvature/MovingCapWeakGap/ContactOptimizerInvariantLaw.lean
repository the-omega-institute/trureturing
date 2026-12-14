import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registrations for the optimizer-independent signed laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition (depthTriangle)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactOffsetJointDistribution
open MovingCapWeakGap.ContactOptimizerInvariantLaw

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactOptimizerInvariantLaw

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def measureArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        ∀ z ∈ cappedUnitDirections, H p z = Q p →
          z.1 = y.1 ∧ (z.2 = y.2 ∨ z.2 = -y.2) ∧
            ∀ ε, contactOffsetObservation A D G p.1 (H p) (Q p) ε z =
              contactOffsetObservation A D G p.1 (H p) (Q p) ε y

private noncomputable def pathArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {t Wcap threshold : ℝ → ℝ} {κ : ℝ},
        Tendsto (fun i => (t i,Wcap i)) (𝓝[>] 0) (𝓝 (0,k)) →
        Tendsto threshold (𝓝[>] 0) (𝓝 0) →
        (∀ᶠ i in 𝓝[>] 0, 0 < t i ∧ 0 < threshold i) →
        Tendsto (fun i => (Wcap i-W (t i))/Real.sqrt (threshold i)) (𝓝[>] 0) (𝓝 κ) →
        ∀ η > 0, ∀ᶠ i in 𝓝[>] 0,
          let p := (t i, Wcap i)
          let ε := threshold i
          (∃ y ∈ cappedUnitDirections, H p y = Q p) ∧
          ∀ y ∈ cappedUnitDirections, H p y = Q p →
            let ν := contactOffsetObservation A D G p.1 (H p) (Q p) ε y
            0 < ν.real univ ∧ ∀ E, MeasurableSet E →
              |ν.real E / ν.real univ - contactOffsetProbability (Real.sqrt a*κ) E| ≤ η


private noncomputable abbrev firstDepth : (ℝ × ℝ) × (ℝ × ℝ) := ((1/4,1),(1,0))

private noncomputable abbrev secondDepth : (ℝ × ℝ) × (ℝ × ℝ) := ((1/4,1/2),(1,0))

private theorem firstDepth_mem : firstDepth ∈ cappedUnitDirections := by
  norm_num [firstDepth,cappedUnitDirections,depthTriangle,euclideanSquare]

private theorem secondDepth_mem : secondDepth ∈ cappedUnitDirections := by
  norm_num [secondDepth,cappedUnitDirections,depthTriangle,euclideanSquare]

private theorem sampleDepths_ne : secondDepth.1 ≠ firstDepth.1 := by
  intro h
  have hUpper := congrArg Prod.snd h
  norm_num [firstDepth,secondDepth] at hUpper

private theorem zero_infimum :
    sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 := by
  rw [(show Set.Nonempty cappedUnitDirections from ⟨firstDepth,firstDepth_mem⟩).image_const]
  simp

private theorem measure_zero_rejected : ¬ measureArena.Law zeroReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hNear := hPath.eventually (law hRoot)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hPositive,hAt⟩ := (hPos.and hNear).exists
  have h := hAt hPositive firstDepth firstDepth_mem
    zero_infimum.symm secondDepth secondDepth_mem zero_infimum.symm
  exact sampleDepths_ne h.1

private theorem path_zero_rejected : ¬ pathArena.Law zeroReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨_,_,_,hContact,_⟩ := law hRoot
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hNear := hPath.eventually hContact
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hPositive,hAt⟩ := (hPos.and hNear).exists
  obtain ⟨y,hy,hyMin,hShared⟩ := hAt hPositive
  have hFirst := (hShared firstDepth firstDepth_mem hyMin).1
  have hSecond := (hShared secondDepth secondDepth_mem hyMin).1
  exact sampleDepths_ne (hSecond.trans hFirst.symm)

noncomputable def measureFamily :
    Registration measureArena (type_of% @moving_cap_contact_observation_independent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_observation_independent, zeroReadout, measure_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity measureArena.Law
    actual zeroReadout measure_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def measureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_observation_independent) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw.moving_cap_contact_observation_independent.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw.measureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨measureArena⟩
  objectArena := .source ⟨measureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source measureArena ⟨measureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw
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

noncomputable def pathFamily :
    Registration pathArena (type_of% @moving_cap_contact_offset_law_every_optimizer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_offset_law_every_optimizer, zeroReadout, path_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity pathArena.Law
    actual zeroReadout path_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def pathAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_offset_law_every_optimizer) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw.moving_cap_contact_offset_law_every_optimizer.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw.pathFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pathArena ⟨pathFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw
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

end ContactOptimizerInvariantLaw
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
