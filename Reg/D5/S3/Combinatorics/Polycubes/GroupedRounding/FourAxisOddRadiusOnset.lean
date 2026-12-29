import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => c) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k c, k ≤ 4 → (IsLeast {t | PhysicalCutoff k t} c ↔ R.readout () () c = 0)

private theorem reject_constant : ¬ arena.Law rejected := by
  intro bad
  have atOne := (bad 4 1 (by decide)).mpr rfl
  exact Nat.one_ne_zero ((physical_cutoff_through_four_axes 4 1 (by decide)).mp atOne)

def cutoffFamily : Registration arena (type_of% @physical_cutoff_through_four_axes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_cutoff_through_four_axes, rejected, reject_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_constant
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_cutoff_through_four_axes) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
      "physical_cutoff_through_four_axes")
    "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset "cutoffFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
