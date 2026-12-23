import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the angular readout for the disagreement volume at fixed excess. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactBranchDisagreementVolume

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume

private abbrev Direction := ℝ × ℝ
private abbrev Sample := (ℝ × ℝ) × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Direction × ℝ)
    (fun _ => Direction)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input => angleDirection input.1 input.2) (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => (1,0)) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ β > 0, ∀ ε ∈ Ioo 0 β, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ y ∈ cappedUnitDirections, H t y = Q t) ∧
        ∀ y ∈ cappedUnitDirections, H t y = Q t →
          let gate : Set ((ℝ × ℝ) × ℝ) :=
            {z | z.1 ∈ depthTriangle 1 ∧ H t (z.1,read (y.2,z.2)) < Q t+ε*t^2}
          let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
          let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
          let event := (plus \ minus) ∪ (minus \ plus)
          ENNReal.ofReal (C₁*t) ≤ (volume : Measure ((ℝ × ℝ) × ℝ)) event ∧
            (volume : Measure ((ℝ × ℝ) × ℝ)) event ≤ ENNReal.ofReal (C₂*t)

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  dsimp only [arena] at law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨β,hβ,hSmall⟩ := law (rho := rho) hRoot
  obtain ⟨C₁,hC₁,_,_,hBand⟩ := hSmall (β/2) ⟨half_pos hβ,half_lt_self hβ⟩
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hAt,ht⟩ := (hBand.and hPos).exists
  obtain ⟨y,hy,hyQ⟩ := hAt.1
  have hVolume := (hAt.2 y hy hyQ).1
  dsimp only [constantReadout,realize] at hVolume
  simp only [branchGate] at hVolume
  have hZero : ENNReal.ofReal (C₁*t) ≤ 0 := by simpa using hVolume
  exact (not_lt_of_ge hZero) (ENNReal.ofReal_pos.mpr (mul_pos hC₁ ht))

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1,0),0), ((0,1),0), ?_⟩
  intro h
  have hFirst := congrArg Prod.fst h
  norm_num [actual,realize,angleDirection] at hFirst

noncomputable def family :
    Registration arena (type_of% @moving_cap_contact_branch_disagreement_volume) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_branch_disagreement_volume, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_branch_disagreement_volume) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume.moving_cap_contact_branch_disagreement_volume.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
