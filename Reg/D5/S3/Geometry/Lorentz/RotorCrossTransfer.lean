import D5.S3.Geometry.Lorentz.RotorCrossTransfer
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the lower bound of the normalized cross transfer. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.RotorCrossTransfer
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.RotorCrossTransfer

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => formFactor k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def transferLaw (R : Realization signature) : Prop :=
  (∀ k : ℝ, 0 ≤ R.readout () () k - 1 + k ^ 2 / 6 ∧
    formFactor k - 1 + k ^ 2 / 6 ≤ k ^ 4 / 128) ∧
  (∀ C : ℝ, (∀ k : ℝ, formFactor k - 1 + k ^ 2 / 6 ≤ C * k ^ 4) → 1 / 128 ≤ C)

private abbrev arena : Arena := ⟨signature, transferLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have lower := (law.1 0).1
  have erasedValue : erased.readout () () (0 : ℝ) = 0 := rfl
  rw [erasedValue] at lower
  norm_num at lower

def source : Registration arena (type_of% formFactor_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨formFactor_sharp, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change formFactor 0 ≠ formFactor 1
    have atZero := (formFactor_sharp.1 0).1
    have atOne := (formFactor_sharp.1 1).2
    intro equal
    rw [equal] at atZero
    norm_num at atZero atOne
    linarith only [atZero, atOne]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    formFactor_sharp (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.RotorCrossTransfer.formFactor_sharp.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.RotorCrossTransfer.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => formFactor k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.RotorCrossTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.RotorCrossTransfer
