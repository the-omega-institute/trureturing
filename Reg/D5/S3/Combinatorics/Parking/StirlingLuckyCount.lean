import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Parking.StirlingLuckyCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Parking.StirlingLuckyCount

open _root_.D5.S3.Combinatorics.Parking.StirlingLuckyCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Nat (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ n k => recurrenceCount n k) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n k : Nat, luckyCount n k = R.readout () n k

private theorem emptyCount : recurrenceCount 0 0 = 1 := by
  simp [recurrenceCount, distribution]

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hzero : luckyCount 0 0 = 0 := h 0 0
  rw [result, emptyCount] at hzero
  cases hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0, 0, 1, ?_⟩
  change recurrenceCount 0 0 ≠ recurrenceCount 0 1
  rw [emptyCount]
  simp [recurrenceCount]

def countFamily : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := dependence

def countAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n k => recurrenceCount n k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Parking.StirlingLuckyCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Parking.StirlingLuckyCount
