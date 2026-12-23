import D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the least feasible pentagon count for exactly two attachment nodes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace twoNode_pentagon_minimum_count

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => twoNodeLengths p) (fun e => nomatch e)

private def emptyLengths : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := IsLeast {p : ℕ | 5 ∈ R.readout () () p} 3

private theorem empty_rejected : ¬ arena.Law emptyLengths :=
  fun h => h.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 3, 0, ?_⟩
  change twoNodeLengths 3 ≠ twoNodeLengths 0
  intro h
  have atThree : 5 ∈ twoNodeLengths 3 := twoNode_pentagon_minimum_count.1
  have atZero : 5 ∈ twoNodeLengths 0 := h ▸ atThree
  have lower : 3 ≤ (0 : ℕ) := twoNode_pentagon_minimum_count.2 atZero
  exact (by decide : ¬ 3 ≤ (0 : ℕ)) lower

def family : Registration arena (type_of% @twoNode_pentagon_minimum_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨twoNode_pentagon_minimum_count, emptyLengths, empty_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyLengths empty_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoNode_pentagon_minimum_count) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments.twoNode_pentagon_minimum_count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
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
      -- Follow the set argument of IsLeast into its predicate and select twoNodeLengths p.
      path := #["fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end twoNode_pentagon_minimum_count

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
