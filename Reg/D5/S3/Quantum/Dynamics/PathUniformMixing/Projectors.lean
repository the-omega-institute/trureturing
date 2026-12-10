import D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The path order determines the normalization in the Hadamard-square sum. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ N => 1 / ((N : ℝ) + 1)) (fun e => nomatch e)

private def zeroNormalization : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law O := ∀ N : ℕ, (∑ r : Fin N, projector r ⊙ projector r) =
    O.readout () () N • (allOnes N + (1 / 2 : ℝ) • (1 + reversal N))

private theorem zeroNormalization_fails : ¬ arena.Law zeroNormalization := by
  intro h
  have hz := h 1
  change (∑ r : Fin 1, projector r ⊙ projector r) = 0 • _ at hz
  rw [sum_hadamard_sq_projectors] at hz
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hz
  norm_num [allOnes, reversal, Matrix.one_apply] at hentry

def normalizationFamily : Registration arena (type_of% @sum_hadamard_sq_projectors) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sum_hadamard_sq_projectors, zeroNormalization, zeroNormalization_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zeroNormalization_fails
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (1 : ℝ) / ((0 : ℕ) + 1) ≠ 1 / ((1 : ℕ) + 1)
    norm_num

def normalizationAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_hadamard_sq_projectors) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``sum_hadamard_sq_projectors "__information_unit"
  realizationName := ``normalizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨normalizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => 1 / ((N : ℝ) + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
