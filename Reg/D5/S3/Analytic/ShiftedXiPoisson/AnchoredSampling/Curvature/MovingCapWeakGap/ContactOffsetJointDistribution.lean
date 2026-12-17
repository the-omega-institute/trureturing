import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registrations for the signed contact-offset laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition (depthTriangle)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction
open MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactOffsetJointDistribution
open MovingCapWeakGap.ContactSublevelVolume

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactOffsetJointDistribution

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def sampleArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let C := A+D
    let a := A*D/C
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
          ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
            let x := scaledDepth p.1 y.1
            let raw (z : (ℝ × ℝ) × ℝ) :=
              let dir := angleDirection y.2 z.2
              (scaledDepth p.1 z.1, (y.2.1*dir.2-y.2.2*dir.1)/p.1)
            let f := contactOffsetChart A D (Real.sqrt (a/ε)) (Real.sqrt (C/ε)) (Real.sqrt (G/ε)) x
            let samples := contactSamples (H p) y.2 (Q p+ε*p.1^2)
            let measure := (volume : Measure (ℝ × ℝ)).prod
              ((volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2)))
            let actual := (measure.restrict samples).map (f ∘ raw)
            0 < actual.real univ ∧
            ∀ E, MeasurableSet E →
              |actual.real E / actual.real univ - contactOffsetProbability (Real.sqrt a*κ) E| ≤ η

private theorem sample_zero_rejected : ¬ sampleArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨W, hW, hSmooth, hContact, _⟩ := law hRoot
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  have hFirst : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hNear := (hFirst.prodMk_nhds (tendsto_const_nhds (x := k))).eventually hContact
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hAt⟩ := (hPos.and hNear).exists
  obtain ⟨y, hy, hyQ, hUnique⟩ := hAt ht
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((1/4,1),(1,0))
  let v : (ℝ × ℝ) × (ℝ × ℝ) := ((1/4,1/2),(1,0))
  have hu : u ∈ cappedUnitDirections := by
    norm_num [u, cappedUnitDirections, depthTriangle, euclideanSquare]
  have hv : v ∈ cappedUnitDirections := by
    norm_num [v, cappedUnitDirections, depthTriangle, euclideanSquare]
  have hEq := ((hUnique u hu hyQ).1).trans ((hUnique v hv hyQ).1).symm
  have hDepth := congrArg Prod.snd hEq
  norm_num [u,v] at hDepth

noncomputable def sampleFamily :
    Registration sampleArena (type_of% @moving_cap_contact_offset_joint_distribution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_offset_joint_distribution, zeroReadout, sample_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity sampleArena.Law
    actual zeroReadout sample_zero_rejected
  dependence := dependence

private abbrev ReferenceQuery := ℝ × Set (ℝ × ℝ × ℝ)

private abbrev referenceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ReferenceQuery) (fun _ => ℝ)

private noncomputable def referenceReading : Realization referenceSignature :=
  realize referenceSignature (fun _ _ query => contactOffsetProbability query.1 query.2)
    (fun e => nomatch e)

private noncomputable def referenceZero : Realization referenceSignature :=
  realize referenceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def referenceArena : Arena where
  signature := referenceSignature
  Law model :=
    let read (c : ℝ) (E : Set (ℝ × ℝ × ℝ)) := model.readout () () (c,E)
    (∀ c : ℝ,
      0 < (volume : Measure (ℝ × ℝ × ℝ)).real (contactOffsetRegion c) ∧
      (volume : Measure (ℝ × ℝ × ℝ)) (contactOffsetRegion c) ≠ ∞ ∧
      (∀ E, MeasurableSet E →
        |read c E - read 0 E| ≤ contactOffsetDistance c) ∧
      let shell := contactOffsetRegion (max c 0) \ contactOffsetRegion (min c 0)
      MeasurableSet shell ∧
        |read c shell - read 0 shell| =
          contactOffsetDistance c) ∧
    (∀ c ≤ 0,
      let h := (Real.sqrt ((-2*c)^2+4)+2*c)/2
      contactOffsetDistance c = 1-h*(3+h^2)/4) ∧
    (∀ c ≥ 0,
      let m := min c 1
      contactOffsetDistance c = (3*m-m^3)/(2+3*m-m^3)) ∧
    Tendsto (fun c : ℝ => contactOffsetDistance c / |c|) (𝓝[≠] 0) (𝓝 (3/2))

private theorem reference_zero_rejected : ¬ referenceArena.Law referenceZero := by
  intro hLaw
  have hShell := (hLaw.1 1).2.2.2.2
  change |(0 : ℝ) - 0| = contactOffsetDistance 1 at hShell
  have hOne := contact_offset_reference_distance.2.2.1 1 zero_le_one
  norm_num at hOne hShell
  linarith

private theorem reference_dependence : ObservationalDependence referenceSignature referenceReading := by
  intro role
  cases role
  refine ⟨(), (0,univ), (0,∅), ?_⟩
  have hPos := (contact_offset_reference_distance.1 0).1
  change contactOffsetProbability 0 univ ≠ contactOffsetProbability 0 ∅
  unfold contactOffsetProbability
  rw [measureReal_empty, zero_div]
  have hMass :
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (contactOffsetRegion 0)).real univ =
        (volume : Measure (ℝ × ℝ × ℝ)).real (contactOffsetRegion 0) := by
    simp [Measure.real]
  rw [hMass]
  exact (div_pos hPos hPos).ne'

noncomputable def referenceFamily :
    Registration referenceArena (type_of% @contact_offset_reference_distance) where
  actual := referenceReading
  bridge := Iff.rfl
  variation := ⟨@contact_offset_reference_distance, referenceZero, reference_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity referenceArena.Law
    referenceReading referenceZero reference_zero_rejected
  dependence := reference_dependence

set_option linter.style.longLine false in
noncomputable def sampleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_offset_joint_distribution) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution.moving_cap_contact_offset_joint_distribution.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution.sampleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sampleArena⟩
  objectArena := .source ⟨sampleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sampleArena ⟨sampleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution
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

set_option linter.style.longLine false in
noncomputable def referenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contact_offset_reference_distance) (Realization referenceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution.contact_offset_reference_distance.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution.referenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨referenceArena⟩
  objectArena := .source ⟨referenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source referenceArena ⟨referenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize referenceSignature referenceReading.readout referenceReading.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution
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

end ContactOffsetJointDistribution
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
