import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the feasible cycle counts as a function of the common length. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => fiveNodeCycleCounts L) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ L : ℕ, 3 ≤ L → L ≤ 5 →
    IsLeast (R.readout () () L) (if L = 3 then 7 else if L = 4 then 5 else 4)

private theorem empty_fails : ¬ arena.Law empty := by
  intro h
  exact (h 3 (by decide) (by decide)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 3, 4, ?_⟩
  change fiveNodeCycleCounts 3 ≠ fiveNodeCycleCounts 4
  intro heq
  have triangles : IsLeast (fiveNodeCycleCounts 3) 7 :=
    fiveNode_minimum_cycle_counts 3 (by decide) (by decide)
  have squares : IsLeast (fiveNodeCycleCounts 4) 5 :=
    fiveNode_minimum_cycle_counts 4 (by decide) (by decide)
  have h : 5 ∈ fiveNodeCycleCounts 3 := heq.symm ▸ squares.1
  exact (by decide : ¬ 7 ≤ 5) (triangles.2 h)

def family : Registration arena (type_of% @fiveNode_minimum_cycle_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fiveNode_minimum_cycle_counts, empty, empty_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual empty empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiveNode_minimum_cycle_counts) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts.fiveNode_minimum_cycle_counts
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => fiveNodeCycleCounts L) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
