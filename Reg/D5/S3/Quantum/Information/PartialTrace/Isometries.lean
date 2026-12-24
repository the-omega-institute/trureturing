import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.PartialTrace.Isometries
import Reg.Support.DependentFamily

/-! The selected readout is the left partial trace of the conjugated state. -/

namespace Reg.D5.S3.Quantum.Information.PartialTrace.Isometries

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft)
open _root_.D5.S3.Quantum.Measurement.AnticoherenceSpinCovariance (partialTraceLeft_isometries)
open Matrix
open scoped Kronecker

set_option autoImplicit false
noncomputable section
universe u v

private abbrev signature : Signature where
  Params := Σ A : Type u, Σ _ : Type v, Fintype A
  State p := Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.2.1 p.2.1 ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p D => @partialTraceLeft _ _ p.2.2 D) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {A : Type u} {B : Type v} [fA : Fintype A] [DecidableEq A] [Fintype B]
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix B B ℂ) (D : Matrix (A × B) (A × B) ℂ),
    R.readout () ⟨A, B, fA⟩ ((U.val ⊗ₖ V) * D * (U.val ⊗ₖ V)ᴴ) =
      V * partialTraceLeft D * Vᴴ

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let A := ULift.{u} Unit
  let B := ULift.{v} Unit
  have he := h (A := A) (B := B) 1 1 1
  change 0 = (1 : Matrix B B ℂ) * partialTraceLeft (1 : Matrix (A × B) (A × B) ℂ) *
    (1 : Matrix B B ℂ)ᴴ at he
  simp only [one_mul, conjTranspose_one, mul_one] at he
  have hp := congrArg (fun M : Matrix B B ℂ => M ⟨()⟩ ⟨()⟩) he
  norm_num [A, B, partialTraceLeft, Matrix.one_apply] at hp

private theorem actual_dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  let A := ULift.{u} Unit
  let B := ULift.{v} Unit
  refine ⟨⟨A, B, inferInstance⟩, 0, 1, ?_⟩
  change partialTraceLeft (0 : Matrix (A × B) (A × B) ℂ) ≠
    partialTraceLeft (1 : Matrix (A × B) (A × B) ℂ)
  intro he
  have hp := congrArg (fun M : Matrix B B ℂ => M ⟨()⟩ ⟨()⟩) he
  norm_num [A, B, partialTraceLeft, Matrix.one_apply] at hp

def source_registration : Registration arena.{u,v} (type_of% @partialTraceLeft_isometries.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partialTraceLeft_isometries.{u,v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partialTraceLeft_isometries.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.PartialTrace.Isometries.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.PartialTrace.Isometries.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p D => @partialTraceLeft _ _ p.2.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.PartialTrace.Isometries
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Quantum.Information.PartialTrace.Isometries
