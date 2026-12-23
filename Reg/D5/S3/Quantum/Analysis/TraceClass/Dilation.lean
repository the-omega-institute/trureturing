import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.TraceClass.Dilation
import Reg.Support.SingleDependentReadout
/-! Source-bound registrations for the trace-norm dilation and adjoint readouts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.TraceClass.Dilation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.CCRAbsoluteValueHS (dilation)
open _root_.D5.S3.Quantum.Analysis.TraceClass.Dilation
  (traceClass_dilation traceClassAdjoint traceClassAdjoint_norm)
open LeanInformationAudit

universe u

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => 2 * x) (fun a => nomatch a)

def shifted : Realization signature :=
  realize signature (fun _ _ x => 2 * x + 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {Y : H →L[ℂ] H} (hY : IsTraceClass Y),
      ∃ hD : IsTraceClass (dilation Y),
        traceNorm (dilation Y) hD = R.readout () () (traceNorm Y hY)

private theorem shifted_fails : ¬ arena.{u}.Law shifted := by
  intro law
  let H := EuclideanSpace ℂ (ULift.{u} Unit)
  have hY : IsTraceClass (0 : H →L[ℂ] H) := isTraceClass_of_finiteDimensional _
  obtain ⟨hD, h⟩ := law hY
  obtain ⟨hD', h'⟩ := traceClass_dilation hY
  have heq : traceNorm (dilation (0 : H →L[ℂ] H)) hD = 2 * traceNorm 0 hY := h'
  change traceNorm (dilation (0 : H →L[ℂ] H)) hD = 2 * traceNorm 0 hY + 1 at h
  linarith

def family : Registration arena.{u} (type_of% (@traceClass_dilation.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@traceClass_dilation, shifted, shifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_fails
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@traceClass_dilation.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.TraceClass.Dilation.traceClass_dilation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.Dilation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => 2 * x) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.Dilation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def adjointActual : Realization signature :=
  realize signature (fun _ _ x => x) (fun a => nomatch a)

def adjointShifted : Realization signature :=
  realize signature (fun _ _ x => x + 1) (fun a => nomatch a)

abbrev adjointArena : Arena where
  signature := signature
  Law R :=
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : TraceClass H), ‖traceClassAdjoint T‖ = R.readout () () ‖T‖

private theorem adjointShifted_fails : ¬ adjointArena.{u}.Law adjointShifted := by
  intro law
  let H := EuclideanSpace ℂ (ULift.{u} Unit)
  let T : TraceClass H := 0
  have h := law T
  change ‖traceClassAdjoint T‖ = ‖T‖ + 1 at h
  rw [traceClassAdjoint_norm] at h
  linarith

def adjointFamily : Registration adjointArena.{u} (type_of% (@traceClassAdjoint_norm.{u})) where
  actual := adjointActual
  bridge := Iff.rfl
  variation := ⟨@traceClassAdjoint_norm, adjointShifted, adjointShifted_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    adjointArena.Law adjointActual adjointShifted adjointShifted_fails
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [adjointActual, realize]

def adjointRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@traceClassAdjoint_norm.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.TraceClass.Dilation.traceClassAdjoint_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.Dilation.adjointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨adjointArena⟩
  objectArena := .source ⟨adjointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source adjointArena ⟨adjointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.Dilation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.TraceClass.Dilation
