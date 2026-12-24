import D5.S3.Quantum.Analysis.TraceClass.LocalizedPowerDifferenceTruncated
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

noncomputable section

open LeanInformationAudit TraceClass
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedPowerDifferenceTruncated

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ x _ => x ≤ -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T W : H →L[ℂ] H) (_hS : ‖S‖ ≤ 1) (_hT : ‖T‖ ≤ 1)
    (hD : IsTraceClass ((S - T) * W)) (hC : IsTraceClass (T * W - W * T)) (n : ℕ),
    ∃ hE : IsTraceClass ((S ^ n - T ^ n) * W),
      R.readout () () (traceNorm ((S ^ n - T ^ n) * W) hE)
        ((n : ℝ) * traceNorm ((S - T) * W) hD +
          (∑ i ∈ Finset.range n, min 2 ((i : ℝ) * ‖S - T‖)) * traceNorm (T * W - W * T) hC)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let H := EuclideanSpace ℂ (ULift.{u} Unit)
  have hcontract : ‖(0 : H →L[ℂ] H)‖ ≤ 1 := by simp
  have hzero : IsTraceClass ((0 : H →L[ℂ] H) * 0 - 0 * 0) := by
    simpa only [zero_mul, sub_zero] using (isTraceClass_zero (H := H))
  have hlocal : IsTraceClass (((0 : H →L[ℂ] H) - 0) * 0) := by
    simpa only [sub_zero, zero_mul] using (isTraceClass_zero (H := H))
  obtain ⟨hD, hbound⟩ := law (H := H) 0 0 0 hcontract hcontract hlocal hzero 0
  change traceNorm _ hD ≤ -1 at hbound
  linarith [traceNorm_nonneg _ hD]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) le_rfl
  norm_num at hbad

def sourceRegistration :
    Registration arena.{u} (type_of% @traceNorm_localized_power_difference_truncated_le.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨traceNorm_localized_power_difference_truncated_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@traceNorm_localized_power_difference_truncated_le.{u}) (Realization signature) Unit Unit where
  unitName := `TraceClass.traceNorm_localized_power_difference_truncated_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedPowerDifferenceTruncated.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.LocalizedPowerDifferenceTruncated
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.TraceClass.LocalizedPowerDifferenceTruncated
