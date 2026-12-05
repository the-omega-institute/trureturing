import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the possible common lengths as a function of the number of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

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
  Law R := ∀ {p : ℕ}, 4 ≤ p →
    IsLeast (R.readout () () p) (if 4 ∣ p ∨ Odd p ∧ 7 ≤ p then 3 else 4)

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact (h (p := 4) (by decide)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 4, 6, ?_⟩
  change threeNodeLengths 4 ≠ threeNodeLengths 6
  intro heq
  have h4 : IsLeast (threeNodeLengths 4) 3 := by
    simpa only [ite_eq_left (show 4 ∣ (4 : ℕ) ∨ Odd (4 : ℕ) ∧ 7 ≤ 4 by decide)] using
      threeNode_minimum_lengths_ge_four (p := 4) (by decide)
  have h6 : IsLeast (threeNodeLengths 6) 4 := by
    simpa only [ite_eq_right (show ¬ (4 ∣ (6 : ℕ) ∨ Odd (6 : ℕ) ∧ 7 ≤ 6) by decide)] using
      threeNode_minimum_lengths_ge_four (p := 6) (by decide)
  have h3 : 3 ∈ threeNodeLengths 6 := heq ▸ h4.1
  have := h6.2 h3
  omega

def family : Registration arena (type_of% @threeNode_minimum_lengths_ge_four) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@threeNode_minimum_lengths_ge_four, empty, empty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeNode_minimum_lengths_ge_four) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.threeNode_minimum_lengths_ge_four
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
