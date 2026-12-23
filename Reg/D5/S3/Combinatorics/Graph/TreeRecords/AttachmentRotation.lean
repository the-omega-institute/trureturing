import D5.S3.Combinatorics.Graph.TreeRecords.AttachmentRotation
import Mathlib.Data.Fin.Tuple.Reflection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.TreeRecords.AttachmentRotation

open DuchiLillo Function LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev CodeParams := Σ n : ℕ, Tree n
private abbrev Interior (n : ℕ) := {x : Label n // x ≠ 0 ∧ x ≠ Fin.last n}

private abbrev codeSignature :=
  signature CodeParams (fun p => Interior p.1) (fun p => Label p.1)

private def actual : Realization codeSignature :=
  realize codeSignature (fun _ p x => p.2.recordCode x) (fun e => nomatch e)

private def zero : Realization codeSignature :=
  realize codeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization codeSignature) : Prop :=
  ∀ {n : ℕ} (T : Tree n) (h : T.NoPair) (x : Interior n),
    (T.rotate h).parent x.val = R.readout () ⟨n, T⟩ x

private abbrev arena : Arena := ⟨codeSignature, law⟩

private def parent : Label 4 → Label 4 := ![0, 2, 0, 0, 1]

private def sample : Tree 4 where
  parent := parent
  parent_zero := by decide
  reaches_zero x := by
    have paths : ∀ v : Label 4, ∃ k : Label 4, parent^[k.val] v = 0 := by decide
    obtain ⟨k, hk⟩ := paths x
    exact ⟨k.val, hk⟩

private theorem sampleSource : sample.NoPair := by
  apply sample.noPair_iff_earlier.mpr
  unfold Tree.Consecutive
  decide

private def one : Interior 4 := ⟨1, by decide⟩
private def two : Interior 4 := ⟨2, by decide⟩

private theorem rejected : ¬ law zero := by
  intro h
  have bad := h sample sampleSource one
  change (sample.rotate sampleSource).parent one.val = 0 at bad
  exact (by decide : (sample.rotate sampleSource).parent one.val ≠ 0) bad

private theorem dependence : ObservationalDependence codeSignature actual := by
  intro i
  cases i
  exact ⟨⟨4, sample⟩, one, two, by decide⟩

def codeFamily : Registration arena (type_of% @Tree.rotate_parent_eq_recordCode) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Tree.rotate_parent_eq_recordCode, zero, rejected⟩
  sensitivity := sensitivity law actual zero rejected
  dependence := dependence

def codeAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@Tree.rotate_parent_eq_recordCode) (Realization codeSignature) Unit Unit where
  unitName := .str ``Tree.rotate_parent_eq_recordCode "__information_unit"
  realizationName := ``codeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨codeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize codeSignature (fun _ p x => p.2.recordCode x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.TreeRecords.AttachmentRotation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.TreeRecords.AttachmentRotation
