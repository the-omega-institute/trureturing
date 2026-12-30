import D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound

open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => 2 * t + 2) (fun e => nomatch e)

private def high : Realization signature :=
  realize signature (fun _ _ t => 2 * t + 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ t : ℕ, 2 ≤ t → t % 2 = 0 → ∀ cut : ℕ,
    PhysicalCutoff (t + 4) cut → V.readout () () t ≤ cut

private theorem reject_high : ¬ arena.Law high := by
  intro h
  have falseBound := h 2 (by decide) (by decide) 6 six_axis_cutoff_six
  exact (by decide : ¬ (7 : ℕ) ≤ 6) falseBound

def lowerBoundFamily : Registration arena (type_of% physical_cutoff_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_cutoff_lower_bound, high, reject_high⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_high
  dependence := fun _ => ⟨(), 2, 4, by
    change (6 : ℕ) ≠ 10
    decide⟩

def lowerBoundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    physical_cutoff_lower_bound (Realization signature) Type Unit where
  unitName := Lean.Name.str ``physical_cutoff_lower_bound "__information_unit"
  realizationName := ``lowerBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨lowerBoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => 2 * t + 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound
