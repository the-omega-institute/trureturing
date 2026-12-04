import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe how the feasible cycle lengths depend on the number of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => threeNodeLengths p) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let lengths := fun p => R.readout () () p
    IsLeast (lengths 1) 12 ∧ IsLeast (lengths 2) 6 ∧ IsLeast (lengths 3) 4

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact h.1.1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 3, ?_⟩
  change threeNodeLengths 1 ≠ threeNodeLengths 3
  intro heq
  have h : 4 ∈ threeNodeLengths 1 := heq.symm ▸ threeNode_minimum_lengths.2.2.1
  have ile := threeNode_minimum_lengths.1.2 h
  omega

def family : Registration arena (type_of% @threeNode_minimum_lengths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threeNode_minimum_lengths, empty, empty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeNode_minimum_lengths) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.threeNode_minimum_lengths
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => threeNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
