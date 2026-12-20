import D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the least feasible ornament count for length `2 * m` at two attachment nodes
when `m` is odd and at least three. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace twoNode_even_minimum_count

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => twoNodeLengths p) (fun e => nomatch e)

private def emptyLengths : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_hm : 3 ≤ m) (_hodd : Odd m),
    IsLeast {p : ℕ | 2 * m ∈ R.readout () m p} 2

private theorem empty_rejected : ¬ arena.Law emptyLengths := by
  intro h
  exact (h (m := 3) (by decide) ⟨1, by decide⟩).1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨3, 2, 0, ?_⟩
  change twoNodeLengths 2 ≠ twoNodeLengths 0
  intro h
  have least := twoNode_even_minimum_count (m := 3) (by decide) ⟨1, by decide⟩
  have atTwo : 2 * 3 ∈ twoNodeLengths 2 := least.1
  have atZero : 2 * 3 ∈ twoNodeLengths 0 := h ▸ atTwo
  have lower : 2 ≤ (0 : ℕ) := least.2 atZero
  exact (by decide : ¬ 2 ≤ (0 : ℕ)) lower

def family : Registration arena (type_of% @twoNode_even_minimum_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twoNode_even_minimum_count, emptyLengths, empty_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyLengths empty_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoNode_even_minimum_count) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven.twoNode_even_minimum_count.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Enter the three theorem binders and select twoNodeLengths p under setOf.
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end twoNode_even_minimum_count

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnamentsEven
