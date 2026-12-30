import D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the grouped and physical odd-radius comparisons. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes
open GroupedRounding.ArbitraryCoverOddPeriod GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.FourAxisOddRadiusOnset

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ gap => gap) (fun e => nomatch e)

private def raised : Realization signature :=
  realize signature (fun _ _ gap => gap + 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℤ) ≠ 1; decide⟩

private def cover : Finset (Finset (Fin 4)) := {∅}

private def rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩

private theorem complete : Function.Surjective rows := by
  intro r
  refine ⟨0, Subtype.ext ?_⟩
  have eq : r.val = ∅ := by simpa [cover] using r.property
  exact eq.symm

private abbrev groupedArena : Arena where
  signature := signature
  Law value := ∀ {k m : ℕ}
    (M : Finset (Finset (Fin k))) (listing : Fin (m + 1) → ↥M),
    Function.Surjective listing →
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℕ, ∀ n ≥ K,
      floorGap M listing (2 * (n + q) + 1) =
        value.readout () () (floorGap M listing (2 * n + 1))

private theorem grouped_rejects_raised : ¬ groupedArena.Law raised := by
  intro law
  obtain ⟨q, _, K, equal⟩ := law cover rows complete
  have bad := equal K le_rfl
  rw [four_axis_floorGap_eq_zero cover _ rows complete,
    four_axis_floorGap_eq_zero cover _ rows complete] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def groupedFamily : Registration groupedArena (type_of% @floor_gap_eventual_odd_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@floor_gap_eventual_odd_period, raised, grouped_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grouped_rejects_raised
  dependence := depends

def groupedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@floor_gap_eventual_odd_period) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``floor_gap_eventual_odd_period "__information_unit"
  realizationName := ``groupedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨groupedArena⟩
  objectArena := .source ⟨groupedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source groupedArena ⟨groupedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gap => gap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg",
        "arg", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
