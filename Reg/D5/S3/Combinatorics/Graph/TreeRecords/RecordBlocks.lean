import D5.S3.Combinatorics.Graph.TreeRecords.RecordBlocks
import Mathlib.Data.Fin.Tuple.Reflection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordBlocks

open DuchiLillo Function LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev BlockParams := Σ n : ℕ, Tree n

private abbrev blockSignature :=
  signature BlockParams (fun p => Label p.1) (fun p => Label p.1)

private def actual : Realization blockSignature :=
  realize blockSignature (fun _ p x => p.2.block x) (fun e => nomatch e)

private def zero : Realization blockSignature :=
  realize blockSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization blockSignature) : Prop :=
  ∀ {n : ℕ} (T : Tree n) (x : Label n),
    R.readout () ⟨n, T⟩ x = max x (T.block (T.parent x))

private abbrev arena : Arena := ⟨blockSignature, law⟩

private def twoVertices : Tree 1 :=
  ⟨fun _ => 0, rfl, fun _ => ⟨1, rfl⟩⟩

private theorem rejected : ¬ law zero := by
  intro h
  have bad := h twoVertices 1
  change (0 : Label 1) = max 1 (twoVertices.block (twoVertices.parent 1)) at bad
  exact (by decide : (0 : Label 1) ≠ max 1 (twoVertices.block (twoVertices.parent 1))) bad

private theorem dependence : ObservationalDependence blockSignature actual := by
  intro i
  cases i
  exact ⟨⟨1, twoVertices⟩, 0, 1, by decide⟩

def blockFamily : Registration arena (type_of% @Tree.block_eq_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Tree.block_eq_max, zero, rejected⟩
  sensitivity := sensitivity law actual zero rejected
  dependence := dependence

def blockAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@Tree.block_eq_max) (Realization blockSignature) Unit Unit where
  unitName := .str ``Tree.block_eq_max "__information_unit"
  realizationName := ``blockFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨blockFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blockSignature (fun _ p x => p.2.block x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.TreeRecords.RecordBlocks
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.TreeRecords.RecordBlocks
