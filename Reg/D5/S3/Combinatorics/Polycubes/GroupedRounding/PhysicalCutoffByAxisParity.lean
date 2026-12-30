import D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 2 * k + 2 + 2 * (k % 2)) (fun e => nomatch e)

private def zeroCutoff : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ k, PhysicalCutoff k (V.readout () () k)

private theorem reject_zero : ¬ arena.Law zeroCutoff := by
  intro h
  exact refutes_cutoff_through_five ⟨0, by decide, h 6⟩

def cutoffFamily : Registration arena (type_of% physical_cutoff_by_axis_parity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_cutoff_by_axis_parity, zeroCutoff, reject_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero
  dependence := fun _ => ⟨(), 0, 2, by
    change 2 ≠ (6 : ℕ)
    decide⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    physical_cutoff_by_axis_parity (Realization signature) Type Unit where
  unitName := Lean.Name.str ``physical_cutoff_by_axis_parity "__information_unit"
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
  readout := some (realize signature (fun _ _ k => 2 * k + 2 + 2 * (k % 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.PhysicalCutoffByAxisParity
