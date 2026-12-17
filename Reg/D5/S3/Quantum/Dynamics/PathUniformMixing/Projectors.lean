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

private abbrev projectorSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Fin (fun N => Matrix (Fin N) (Fin N) ℝ)

private def projectorActual : Realization projectorSignature :=
  realize projectorSignature (fun _ _ => projector) (fun e => nomatch e)

private def projectorRejected : Realization projectorSignature :=
  realize projectorSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev projectorArena : Arena where
  signature := projectorSignature
  Law O := ∀ N : ℕ, (∑ r : Fin N, O.readout () N r) = 1

private theorem projectorRejected_fails : ¬ projectorArena.Law projectorRejected := by
  intro h
  have hz : (0 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simpa [projectorRejected, realize] using h 1
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hz
  norm_num [Matrix.one_apply] at hentry

private theorem projector_depends (R : Unit) :
    ∃ N : ℕ, ∃ i j : Fin N, projectorActual.readout R N i ≠ projectorActual.readout R N j := by
  refine ⟨2, 0, 1, ?_⟩
  change projector (0 : Fin 2) ≠ projector 1
  intro he
  have hs := sum_signed_projectors 2
  rw [Fin.sum_univ_two, ← he] at hs
  have hz : (0 : Matrix (Fin 2) (Fin 2) ℝ) = reversal 2 := by
    simpa [modeSign] using hs
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hz
  norm_num [reversal, show (1 : Fin 2).rev = 0 by decide] at hentry

private abbrev signSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Fin (fun _ => ℝ)

private def signActual : Realization signSignature :=
  realize signSignature (fun _ _ => modeSign) (fun e => nomatch e)

private def signRejected : Realization signSignature :=
  realize signSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev signArena : Arena where
  signature := signSignature
  Law O := ∀ N : ℕ, (∑ r : Fin N, O.readout () N r • projector r) = reversal N

private theorem signRejected_fails : ¬ signArena.Law signRejected := by
  intro h
  have hz : (0 : Matrix (Fin 1) (Fin 1) ℝ) = reversal 1 := by
    simpa [signRejected, realize] using h 1
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hz
  norm_num [reversal, show (0 : Fin 1).rev = 0 by decide] at hentry

private theorem sign_depends (R : Unit) :
    ∃ N : ℕ, ∃ i j : Fin N, signActual.readout R N i ≠ signActual.readout R N j := by
  refine ⟨2, 0, 1, ?_⟩
  change modeSign (0 : Fin 2) ≠ modeSign 1
  norm_num [modeSign]


def projectorFamily : Registration projectorArena (type_of% @sum_projectors) where
  actual := projectorActual
  bridge := Iff.rfl
  variation := ⟨sum_projectors, projectorRejected, projectorRejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ projectorRejected_fails
  dependence := projector_depends

def projectorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_projectors) (Realization projectorSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_projectors "__information_unit"
  realizationName := ``projectorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectorArena⟩
  objectArena := .source ⟨projectorArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source projectorArena ⟨projectorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectorSignature (fun _ _ => projector) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def signFamily : Registration signArena (type_of% @sum_signed_projectors) where
  actual := signActual
  bridge := Iff.rfl
  variation := ⟨sum_signed_projectors, signRejected, signRejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ signRejected_fails
  dependence := sign_depends

def signAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_signed_projectors) (Realization signSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_signed_projectors "__information_unit"
  realizationName := ``signFamily
  realizationSource := none
  generated := false
  arena := .source ⟨signArena⟩
  objectArena := .source ⟨signArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source signArena ⟨signFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signSignature (fun _ _ => modeSign) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
