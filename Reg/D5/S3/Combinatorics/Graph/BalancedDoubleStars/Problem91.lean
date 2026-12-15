import D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The leastness readout at six on sets of admissible leaf counts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ counts => IsLeast counts) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := R.readout () () avoidingLeafCounts 6

private theorem rejected_law : ¬ arena.Law rejected :=
  fun h => h

def leastLeafCountFamily : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), avoidingLeafCounts, (∅ : Set ℕ), ?_⟩
    intro h
    have hSix : IsLeast avoidingLeafCounts 6 = IsLeast (∅ : Set ℕ) 6 := congrFun h 6
    exact (hSix.mp result).1

def leastLeafCountAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``result "__information_unit"
  realizationName := ``leastLeafCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨leastLeafCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ counts => IsLeast counts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.Problem91
