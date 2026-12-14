import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the angular readout for the leading disagreement coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactBranchDisagreementCoefficient

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient

private abbrev Direction := ℝ × ℝ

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
    let F := 𝓝[>] (0:ℝ)
    let G := jointSeparation rho (0,k,k)
    let A (z : ℝ × ℝ) := (z.1^2-k^2)*anchorScaleCoefficient rho 1 +
      (z.2-k)^2*radialCoefficient rho rho 1 +
      leadingGap rho 1/z.1^3-leadingGap rho 1/k^3
    let C (z : ℝ × ℝ) :=
      -(z.1*(rho*(z.2-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))
    ∃ β > 0, ∀ ε ∈ Ioo 0 β,
      let density (z : ℝ × ℝ) := if 0 < z.1 ∧ z.1 ≤ z.2 ∧ A z < ε then 4*|C z| /G else 0
      let coefficient := ∫ z, density z
      0 < coefficient ∧ Integrable density ∧
        (∀ᶠ t in F, ∃ y ∈ cappedUnitDirections, H t y = Q t) ∧
        ∀ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t) →
          let event (t : ℝ) :=
            let gate : Set ((ℝ × ℝ) × ℝ) :=
              {z | z.1 ∈ depthTriangle 1 ∧ H t (z.1,read ((y t).2,z.2)) < Q t+ε*t^2}
            let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
            let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
            (plus \ minus) ∪ (minus \ plus)
          (∀ᶠ t in F, Integrable
            (fun z => ((volume : Measure ℝ) (Prod.mk z ⁻¹' event t)).toReal/t)) ∧
          Tendsto (fun t => ((volume : Measure ((ℝ × ℝ) × ℝ)) (event t)).toReal/t)
            F (𝓝 coefficient) ∧
          Tendsto (fun t => ∫ z, |((volume : Measure ℝ) (Prod.mk z ⁻¹' event t)).toReal/t - density z|)
            F (𝓝 0)

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  classical
  dsimp only [arena] at law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let H (t : ℝ) := contactHessian rho (t,k)
  let Q (t : ℝ) := contactInfimum rho (t,k)
  let F := 𝓝[>] (0:ℝ)
  obtain ⟨β,hβ,hSmall⟩ := law (rho := rho) hRoot
  obtain ⟨hPositive,_,hExists,hLimit⟩ := hSmall (β/2) ⟨half_pos hβ,half_lt_self hβ⟩
  let y (t : ℝ) := if h : ∃ y ∈ cappedUnitDirections, H t y = Q t then h.choose
    else ((0,0),(0,0))
  have hy : ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t := by
    filter_upwards [hExists] with t ht
    change ∃ y ∈ cappedUnitDirections, H t y = Q t at ht
    simpa only [y,dite_eq_left ht] using ht.choose_spec
  have h := (hLimit y hy).2.1
  dsimp only [constantReadout,realize] at h
  simp only [branchGate, Set.mem_ofPred_eq, Set.sdiff_self, union_empty, measure_empty, ENNReal.toReal_zero, zero_div] at h
  exact hPositive.ne' (tendsto_nhds_unique h tendsto_const_nhds)

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1,0),0), ((0,1),0), ?_⟩
  intro h
  have hFirst := congrArg Prod.fst h
  norm_num [actual,realize,angleDirection] at hFirst

noncomputable def family :
    Registration arena (type_of% @moving_cap_contact_branch_disagreement_coefficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_contact_branch_disagreement_coefficient, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_contact_branch_disagreement_coefficient) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient.moving_cap_contact_branch_disagreement_coefficient.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
