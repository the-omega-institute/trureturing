import D5.S3.Algebra.FourElementField
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the inverse of an element in the statement on the laws of the
field with four elements. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.FourElementField

open _root_.D5.S3.Algebra.FourElementField
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (F2 F4)

noncomputable section

namespace FieldLaws

private abbrev sig : Signature :=
  signature Unit (fun _ => F4) (fun _ => F4)

private def actual : Realization sig :=
  realize sig (fun _ _ a => a.inv) (fun e => nomatch e)

/-- Every inverse is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .zero) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := F4.ring.Laws ∧ (∀ a : F4, a.mul (R.readout () () a) = F4.one ↔ ¬ a = F4.zero) ∧
    (∀ a : F4, (a.mul a).mul a = F4.one ↔ ¬ a = F4.zero) ∧
    F4.two.mul F4.two = F4.two.add F4.one

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  nomatch (h.2.1 .one).mpr (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual :=
  fun _ => ⟨(), .zero, .one, fun h => nomatch h⟩

def source : Registration arena (type_of% @field_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@field_laws, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@field_laws) (Realization sig) Unit Unit where
  unitName := .str ``field_laws "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a => a.inv)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FourElementField
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FieldLaws

end

end Reg.D5.S3.Algebra.FourElementField
