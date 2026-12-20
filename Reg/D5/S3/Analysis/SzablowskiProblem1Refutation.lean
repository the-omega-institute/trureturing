import D5.S3.Analysis.SzablowskiProblem1Refutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The series-value observation on the full guarded telescope of the order-one witness. -/

set_option autoImplicit false

open _root_.D5.S3.Analysis.SzablowskiProblem1Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analysis.SzablowskiProblem1Refutation

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ x => (x + 55) / (64 * (5 / 4 - x))) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (r : Realization signature) : Prop :=
  ∀ {x : ℝ}, |x| ≤ 1 / 4 → witnessGenerating x (1 / 2) = r.readout () () x

private theorem rejectedLaw : ¬ law zeroReadout := by
  intro h
  have hz := @h 0 (by norm_num)
  have hv := witness_generating_half (x := 0) (by norm_num)
  change witnessGenerating 0 (1 / 2) = 0 at hz
  rw [hz] at hv
  norm_num at hv

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1 / 4, ?_⟩
  change ((0 : ℝ) + 55) / (64 * (5 / 4 - 0)) ≠
    ((1 / 4 : ℝ) + 55) / (64 * (5 / 4 - 1 / 4))
  norm_num

private def arena : Arena := ⟨signature, law⟩

noncomputable def source : Registration arena (type_of% @witness_generating_half) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@witness_generating_half, zeroReadout, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout rejectedLaw
  dependence := dependence

noncomputable def seriesValueRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@witness_generating_half) (Realization signature) Type Unit where
  unitName := `D5.S3.Analysis.SzablowskiProblem1Refutation.witness_generating_half.audit
  realizationName := `Reg.D5.S3.Analysis.SzablowskiProblem1Refutation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ x => (x + 55) / (64 * (5 / 4 - x))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.SzablowskiProblem1Refutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analysis.SzablowskiProblem1Refutation
