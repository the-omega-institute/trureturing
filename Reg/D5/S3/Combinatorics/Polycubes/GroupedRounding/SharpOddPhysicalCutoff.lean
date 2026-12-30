import D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the least odd-axis physical cutoff. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffFiveRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 2 * k - 8) (fun e => nomatch e)

private def zeroCutoff : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law value := ∀ k, k % 2 = 1 → 7 ≤ k →
    IsLeast {c : ℕ | PhysicalCutoff k c} (value.readout () () k)

private theorem reject_zero : ¬ arena.Law zeroCutoff := by
  intro h
  exact refutes_cutoff_through_five ⟨0, by decide, (h 7 (by decide) (by decide)).1⟩

def leastCutoffFamily : Registration arena (type_of% sharp_odd_least_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_odd_least_cutoff, zeroCutoff, reject_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero
  dependence := fun _ => ⟨(), 7, 9, by
    change 6 ≠ (10 : ℕ)
    decide⟩

def leastCutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    sharp_odd_least_cutoff (Realization signature) Type Unit where
  unitName := Lean.Name.str ``sharp_odd_least_cutoff "__information_unit"
  realizationName := ``leastCutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨leastCutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => 2 * k - 8) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff
