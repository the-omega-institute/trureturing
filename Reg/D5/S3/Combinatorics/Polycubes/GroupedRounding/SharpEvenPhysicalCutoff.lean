import D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the least even-axis physical cutoff. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 2 * k - 6) (fun e => nomatch e)

private def zeroCutoff : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law value := ∀ k, k % 2 = 0 → 6 ≤ k →
    IsLeast {c : ℕ | PhysicalCutoff k c} (value.readout () () k)

private theorem reject_zero : ¬ arena.Law zeroCutoff := by
  intro h
  exact refutes_cutoff_through_five ⟨0, by decide, (h 6 (by decide) (by decide)).1⟩

def leastCutoffFamily : Registration arena (type_of% sharp_even_least_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_even_least_cutoff, zeroCutoff, reject_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_zero
  dependence := fun _ => ⟨(), 6, 8, by
    change 6 ≠ (10 : ℕ)
    decide⟩

def leastCutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    sharp_even_least_cutoff (Realization signature) Type Unit where
  unitName := Lean.Name.str ``sharp_even_least_cutoff "__information_unit"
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
  readout := some (realize signature (fun _ _ k => 2 * k - 6) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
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

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
