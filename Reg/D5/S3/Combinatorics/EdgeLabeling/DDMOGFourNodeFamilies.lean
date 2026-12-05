import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe feasible common lengths as a function of the number of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => fourNodeLengths p) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ}, 5 ≤ p →
    IsLeast (R.readout () () p) (if p = 5 ∨ p % 4 = 2 then 4 else 3)

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact (h (p := 5) (by decide)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 5, 7, ?_⟩
  change fourNodeLengths 5 ≠ fourNodeLengths 7
  intro heq
  have h5 : IsLeast (fourNodeLengths 5) 4 := by
    simpa only [ite_eq_left (show (5 : ℕ) = 5 ∨ 5 % 4 = 2 by decide)] using
      fourNode_minimum_lengths_ge_five (p := 5) (by decide)
  have h7 : IsLeast (fourNodeLengths 7) 3 := by
    simpa only [ite_eq_right (show ¬ ((7 : ℕ) = 5 ∨ 7 % 4 = 2) by decide)] using
      fourNode_minimum_lengths_ge_five (p := 7) (by decide)
  have h3 : 3 ∈ fourNodeLengths 5 := heq.symm ▸ h7.1
  have := h5.2 h3
  omega

def family : Registration arena (type_of% @fourNode_minimum_lengths_ge_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fourNode_minimum_lengths_ge_five, empty, empty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fourNode_minimum_lengths_ge_five) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies.fourNode_minimum_lengths_ge_five
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => fourNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeFamilies
