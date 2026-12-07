import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the limits of both minimizing ratios and the attained gap coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
  (optimizer_limits_at_zero)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def endpointZero : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def endpointArena : Arena where
  signature := endpointSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
        IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto a (𝓝[Ioc 0 1] 0) (𝓝 (2 / 3)) ∧
      Tendsto b (𝓝[Ioc 0 1] 0) (𝓝 (1 / Real.sqrt 3)) ∧
      Tendsto (fun t => quadraticGapQuotient (profile t) (a t) (b t))
        (𝓝[Ioc 0 1] 0) (𝓝 (81 / 2 + 27 * Real.sqrt 3))

private theorem endpointZero_rejected : ¬ endpointArena.Law endpointZero := by
  intro law
  let a (_ : ℝ) : ℝ := 1 / 2
  let b (_ : ℝ) : ℝ := 1 / 4
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    refine ⟨by norm_num [a], ?_⟩
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    infer_instance
  have hconst : Tendsto a (𝓝[Ioc 0 1] 0) (𝓝 (1 / 2)) := tendsto_const_nhds
  have h := tendsto_nhds_unique hconst (law a b ha hb).1
  norm_num at h

private theorem endpointDependence : ObservationalDependence endpointSignature endpointActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def endpointFamily : Registration endpointArena (type_of% @optimizer_limits_at_zero) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨optimizer_limits_at_zero, endpointZero, endpointZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    endpointActual endpointZero endpointZero_rejected
  dependence := endpointDependence

set_option linter.style.longLine false in
def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@optimizer_limits_at_zero) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap.optimizer_limits_at_zero.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature endpointActual.readout endpointActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
