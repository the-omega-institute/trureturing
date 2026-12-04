import D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the possible common lengths as a function of the number of cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => twoNodeLengths p) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ}, 0 < p →
    IsLeast (R.readout () () p) (if p = 1 then 8 else if 4 ∣ p ∨ Odd p ∧ 5 ≤ p then 3 else 4)

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact (h (p := 4) (by decide)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 1, 4, ?_⟩
  change twoNodeLengths 1 ≠ twoNodeLengths 4
  intro heq
  have h1 : IsLeast (twoNodeLengths 1) 8 := by
    simpa using twoNode_minimum_lengths (p := 1) (by decide)
  have h4 : IsLeast (twoNodeLengths 4) 3 := by
    simpa only [if_neg (by decide : (4 : ℕ) ≠ 1),
      if_pos (by decide : 4 ∣ (4 : ℕ) ∨ Odd (4 : ℕ) ∧ 5 ≤ 4)] using
      twoNode_minimum_lengths (p := 4) (by decide)
  have h3 : 3 ∈ twoNodeLengths 1 := heq.symm ▸ h4.1
  have := h1.2 h3
  omega

def family : Registration arena (type_of% @twoNode_minimum_lengths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twoNode_minimum_lengths, empty, empty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoNode_minimum_lengths) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments.twoNode_minimum_lengths
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => twoNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
