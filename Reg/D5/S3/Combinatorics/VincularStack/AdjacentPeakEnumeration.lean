import D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The sorting-class count varies with the permutation length. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration

open _root_.D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration
open _root_.D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine (zhaoTableFourSortingCount)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => zhaoTableFourSortingCount n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 < n → R.readout () () n = zhaoTableFourLargeSchroeder (n - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hfirst := h 1 (by decide)
  change 0 = zhaoTableFourLargeSchroeder 0 at hfirst
  norm_num [zhaoTableFourLargeSchroeder] at hfirst

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change zhaoTableFourSortingCount 1 ≠ zhaoTableFourSortingCount 2
  rw [result 1 (by decide), result 2 (by decide)]
  decide

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration.unit
  realizationName := `Reg.D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => zhaoTableFourSortingCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.VincularStack.AdjacentPeakEnumeration
