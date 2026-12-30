import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read whether the selected natural cutoff satisfies the physical period. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ cut => PhysicalCutoff 7 cut) (fun e => nomatch e)

private def zeroEndpoint : Realization signature :=
  realize signature (fun _ _ _ => PhysicalCutoff 7 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () 6

private theorem zero_fails : ¬ PhysicalCutoff 7 0 :=
  fun h => refutes_cutoff_through_five ⟨0, by decide, h⟩

private theorem reject_zero : ¬ arena.Law zeroEndpoint := zero_fails

def cutoffFamily : Registration arena (type_of% seven_axis_cutoff_six) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨seven_axis_cutoff_six, zeroEndpoint, reject_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zeroEndpoint
    reject_zero
  dependence := by
    intro _
    exact ⟨(), 6, 0, fun eq => zero_fails (eq.mp seven_axis_cutoff_six)⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    seven_axis_cutoff_six (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``seven_axis_cutoff_six "__information_unit"
  realizationName := ``cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cut => PhysicalCutoff 7 cut) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
