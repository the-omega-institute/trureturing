import D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw hiding vertexFrame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory

noncomputable section

namespace Orthogonality

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.transpose) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ g : Fin 64, r.readout () () (beatMatrix g) * beatMatrix g = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (zero_ne_one : (0 : Mat) ≠ 1) (by simpa [erased, realize] using h 0)

def family : Registration arena (type_of% @act_orthogonal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@act_orthogonal, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@act_orthogonal) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.act_orthogonal.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame.Orthogonality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.transpose) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orthogonality

namespace Trace

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Mat) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.trace) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Fin 64) (M : Mat), r.readout () () (act g M) = M.trace

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 1
  norm_num [erased, realize, Matrix.trace_one, Axis] at e

def family : Registration arena (type_of% @act_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@act_trace, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize, Matrix.trace_one, Axis]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@act_trace) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.act_trace.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame.Trace.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trace

namespace Multiplication

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Fin 64) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ g M => act g M) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Fin 64) (M N : Mat), r.readout () g (M * N) = act g M * act g N

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 1 1
  rw [← act_mul, mul_one] at e
  have t := congrArg Matrix.trace e
  norm_num [erased, realize, act_trace, Matrix.trace_one, Axis] at t

def family : Registration arena (type_of% @act_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@act_mul, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have e := congrArg Matrix.trace h
    norm_num [actual, realize, act_trace, Matrix.trace_one, Axis] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@act_mul) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.act_mul.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame.Multiplication.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g M => act g M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Multiplication

namespace SquareNormalization

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Fin 64) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ g M => act g M) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Fin 64) (M : Mat), squareNormalize (act g M) = r.readout () g (squareNormalize M)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 1
  rw [act_squareNormalize] at e
  have t := congrArg Matrix.trace e
  norm_num [erased, realize, act_trace, squareNormalize, Matrix.trace_one, Axis] at t

def family : Registration arena (type_of% @act_squareNormalize) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@act_squareNormalize, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have e := congrArg Matrix.trace h
    norm_num [actual, realize, act_trace, Matrix.trace_one, Axis] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@act_squareNormalize) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.act_squareNormalize.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame.SquareNormalization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g M => act g M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareNormalization

namespace Dephasing

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Fin 64) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ g M => act g M) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (g : Fin 64) (c : ℝ) (j : Row) (M : Mat),
    frameDephase c (beatPerm g j) (act g M) = r.readout () g (frameDephase c j M)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h 0 1 0 1
  have t := congrArg Matrix.trace e
  norm_num [erased, realize, frameDephase, act_trace, Matrix.trace_one, Axis] at t

def family : Registration arena (type_of% @act_dephase) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@act_dephase, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have e := congrArg Matrix.trace h
    norm_num [actual, realize, act_trace, Matrix.trace_one, Axis] at e

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@act_dephase) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory.act_dephase.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame.Dephasing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ g M => act g M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dephasing

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame
