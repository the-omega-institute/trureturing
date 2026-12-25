import D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Distance and returned-tick readouts for the compact fill evaluator. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedFillTick
open _root_.D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev tickSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actualDistance : Realization tickSignature :=
  realize tickSignature (fun _ _ D => D) (fun e => nomatch e)

private def zeroDistance : Realization tickSignature :=
  realize tickSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem tick_depends : ObservationalDependence tickSignature actualDistance := by
  intro _
  exact ⟨(), 0, 1, Nat.zero_ne_one⟩

private abbrev tickArena : Arena where
  signature := tickSignature
  Law T := ∀ {k m : Nat} (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (_complete : Function.Surjective rows),
    compactRectangleTick (T.readout () () D) r M rows = rectangleTick D r M rows ∧
      compactVisitBudget r M rows ≤ (6 * (groupList M).length + 2) * (k * (r / 2) + 1) ^ m

private theorem reject_tick_zero : ¬ tickArena.Law zeroDistance := by
  intro law
  let M := Finset.univ.image fourSingletons
  let rows := listedRows fourSingletons
  have complete : Function.Surjective rows := by
    intro U
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp U.property
    exact ⟨j, Subtype.ext eqn⟩
  have bad := (law 5 1 M rows complete).1
  change compactRectangleTick 0 1 M rows = rectangleTick 5 1 M rows at bad
  rw [GroupedFillTick.four_singletons_tick_two] at bad
  have rejects : compactRectangleTick 0 1 M rows ≠ some 7 := by decide +kernel
  exact rejects bad

def tickFamily : Registration tickArena (type_of% @compact_rectangle_tick_spec) where
  actual := actualDistance
  bridge := Iff.rfl
  variation := ⟨@compact_rectangle_tick_spec, zeroDistance, reject_tick_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_tick_zero
  dependence := tick_depends

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compact_rectangle_tick_spec) (Realization tickSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick.compact_rectangle_tick_spec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick.tickFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tickArena⟩
  objectArena := .source ⟨tickArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tickArena ⟨tickFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tickSignature (fun _ _ D => D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fixtureSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Option ℕ)

private def actualFixture : Realization fixtureSignature :=
  realize fixtureSignature (fun _ _ tick => some tick) (fun e => nomatch e)

private def noFixture : Realization fixtureSignature :=
  realize fixtureSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem fixture_depends : ObservationalDependence fixtureSignature actualFixture := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (some 0 : Option ℕ) ≠ some 1
  decide

private abbrev fixtureArena : Arena where
  signature := fixtureSignature
  Law T := compactRectangleTick 5 1 _ (listedRows fourSingletons) = T.readout () () 7

private theorem reject_fixture_none : ¬ fixtureArena.Law noFixture := by
  intro bad
  change compactRectangleTick 5 1 _ (listedRows fourSingletons) = (none : Option ℕ) at bad
  have exactTick : compactRectangleTick 5 1 _ (listedRows fourSingletons) = some 7 :=
    CompactGroupedFillTick.four_singletons_tick_two
  rw [exactTick] at bad
  contradiction

def fixtureFamily : Registration fixtureArena (type_of% CompactGroupedFillTick.four_singletons_tick_two) where
  actual := actualFixture
  bridge := Iff.rfl
  variation := ⟨CompactGroupedFillTick.four_singletons_tick_two, noFixture, reject_fixture_none⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_fixture_none
  dependence := fixture_depends

def fixtureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    CompactGroupedFillTick.four_singletons_tick_two (Realization fixtureSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick.four_singletons_tick_two.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick.fixtureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixtureArena⟩
  objectArena := .source ⟨fixtureArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source fixtureArena ⟨fixtureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixtureSignature (fun _ _ tick => some tick) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
