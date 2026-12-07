import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the feasible-count set at the literal common length six. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeCycleCounts
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => fiveNodeCycleCounts L) (fun e => nomatch e)

private def triangleCounts : Realization signature :=
  realize signature (fun _ _ _ => fiveNodeCycleCounts 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := IsLeast (R.readout () () 6) 4

private theorem four_not_triangle_count : 4 ∉ fiveNodeCycleCounts 3 := by
  intro h
  have triangles : IsLeast (fiveNodeCycleCounts 3) 7 :=
    fiveNode_minimum_cycle_counts 3 (by decide) (by decide)
  exact (by decide : ¬ 7 ≤ 4) (triangles.2 h)

private theorem triangleCounts_fail : ¬ arena.Law triangleCounts :=
  fun h => four_not_triangle_count h.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 3, 6, ?_⟩
  change fiveNodeCycleCounts 3 ≠ fiveNodeCycleCounts 6
  intro h
  exact four_not_triangle_count (h.symm ▸ fiveNode_sixCycle_minimum_count.1)

def family : Registration arena (type_of% @fiveNode_sixCycle_minimum_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fiveNode_sixCycle_minimum_count, triangleCounts, triangleCounts_fail⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual triangleCounts triangleCounts_fail
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiveNode_sixCycle_minimum_count) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts.fiveNode_sixCycle_minimum_count
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeSixCycleCounts
