import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation

namespace Reg.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open _root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Function
noncomputable section

namespace up_iterate_ge

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k x => U^[k] x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x : ℕ}, 0 < x → ∀ (k : ℕ), x + k ≤ R.readout () k x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (1 + 0 ≤ (0 : ℕ))) (h (x := 1) (by decide) 0)

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k x => U^[k] x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end up_iterate_ge

end
end Reg.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
