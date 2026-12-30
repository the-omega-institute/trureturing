import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffSix
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ cut => cut) (fun e => nomatch e)

private def zeroEndpoint : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ k cut, PhysicalCutoff (k+1) cut → PhysicalCutoff k (V.readout () () cut)

private theorem reject_zero : ¬ arena.Law zeroEndpoint := by
  intro law
  have invalid : PhysicalCutoff 6 0 := law 6 6 seven_axis_cutoff_six
  exact refutes_cutoff_through_five ⟨0, by decide, invalid⟩

def cutoffFamily : Registration arena (type_of% physical_cutoff_of_succ) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_cutoff_of_succ, zeroEndpoint, reject_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    physical_cutoff_of_succ (Realization signature) Type Unit where
  unitName := Lean.Name.str ``physical_cutoff_of_succ "__information_unit"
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
  readout := some (realize signature (fun _ _ cut => cut) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
