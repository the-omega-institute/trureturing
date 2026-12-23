import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the feasible-length set at the literal cycle count three. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => fiveNodeLengths p) (fun e => nomatch e)

private def emptyLengths : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := IsLeast (R.readout () () 3) 7

private theorem empty_fails : ¬ arena.Law emptyLengths :=
  fun h => h.1

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 3, 6, ?_⟩
  change fiveNodeLengths 3 ≠ fiveNodeLengths 6
  intro h
  have six_attains : 4 ∈ fiveNodeLengths 6 :=
    (fiveNode_minimum_lengths_ge_six (p := 6) (by decide)).1.1
  exact (by decide : ¬ 7 ≤ 4) (threeCycles_fiveNode_minimum.2 (h.symm ▸ six_attains))

def family : Registration arena (type_of% @threeCycles_fiveNode_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threeCycles_fiveNode_minimum, emptyLengths, empty_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyLengths empty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeCycles_fiveNode_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => fiveNodeLengths p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeThreeCycles
