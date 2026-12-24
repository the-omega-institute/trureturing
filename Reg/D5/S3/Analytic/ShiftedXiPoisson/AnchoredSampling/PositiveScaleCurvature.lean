import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for curvature of the extended gap quotient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
  (gap_quotient_curvature)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Interval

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
      ∀ t a r : ℝ, t ∈ Ioc 0 1 → a ∈ Ioo 0 1 → r ∈ Ioo 0 1 →
        deriv (profile t) a = 0 →
        (iteratedDeriv 2 (quadraticGapQuotient (profile t) a) r =
          ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s) * iteratedDeriv 4 (profile t) (a + s * (r - a))) ∧
        0 < ∫ s in (0 : ℝ)..1, s ^ 2 * (1 - s) * iteratedDeriv 4 (profile t) (a + s * (r - a))

private theorem endpointZero_rejected : ¬ endpointArena.Law endpointZero := by
  intro law
  have h := (law 1 (1 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by simp [endpointZero, realize])).2
  change 0 < ∫ s in (0 : ℝ)..1,
    s ^ 2 * (1 - s) * iteratedDeriv 4 (fun _ : ℝ => (0 : ℝ))
      (1 / 2 + s * (1 / 3 - 1 / 2)) at h
  simp at h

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

def endpointFamily : Registration endpointArena (type_of% @gap_quotient_curvature) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨gap_quotient_curvature, endpointZero, endpointZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    endpointActual endpointZero endpointZero_rejected
  dependence := endpointDependence

set_option linter.style.longLine false in
def endpointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_quotient_curvature) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature.gap_quotient_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature.endpointFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleCurvature
