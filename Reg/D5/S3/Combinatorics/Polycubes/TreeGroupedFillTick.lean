import D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Distance and returned-tick readouts for the tree-indexed fill evaluator. -/

open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedFillTick
open _root_.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
open _root_.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick.TreeCoordinates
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
  Law T := ∀ {k m : Nat} (tree : Tree m) (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (_complete : Function.Surjective rows),
    treeTick tree (T.readout () () D) r M rows = rectangleTick D r M rows ∧
      visits tree (groupedColumns M r rows) ≤ (6 * (groupList M).length + 2) *
        ∏ j : Fin m, ((r / 2) * ((((rows (tree.parent j)).val \ (rows j.succ).val).card) +
          (((rows j.succ).val \ (rows (tree.parent j)).val).card)) + 1)

private def star : Tree 3 where
  parent := fun _ => 0
  earlier := fun j => Nat.zero_lt_succ j.val

private theorem reject_tick_zero : ¬ tickArena.Law zeroDistance := by
  intro law
  let M := Finset.univ.image fourSingletons
  let rows := listedRows fourSingletons
  have complete : Function.Surjective rows := by
    intro U
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp U.property
    exact ⟨j, Subtype.ext eqn⟩
  have bad := (law star 5 1 M rows complete).1
  change treeTick star 0 1 M rows = rectangleTick 5 1 M rows at bad
  rw [GroupedFillTick.four_singletons_tick_two] at bad
  have rejects : treeTick star 0 1 M rows ≠ some 7 := by decide +kernel
  exact rejects bad

def tickFamily : Registration tickArena (type_of% @tree_rectangle_tick_spec) where
  actual := actualDistance
  bridge := Iff.rfl
  variation := ⟨@tree_rectangle_tick_spec, zeroDistance, reject_tick_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_tick_zero
  dependence := tick_depends

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tree_rectangle_tick_spec) (Realization tickSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick.tree_rectangle_tick_spec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick.tickFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 3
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
  Law T := pathCoverFeasible ∧ pathCellCount = 48 ∧ (∀ root, 60 ≤ pathStarCellCount root) ∧
    pathTick = T.readout () () 22

private theorem reject_fixture_none : ¬ fixtureArena.Law noFixture := by
  intro bad
  have badTick := bad.2.2.2
  change pathTick = (none : Option ℕ) at badTick
  rw [TreeGroupedFillTick.path_rectangle.2.2.2] at badTick
  contradiction

def fixtureFamily : Registration fixtureArena (type_of% TreeGroupedFillTick.path_rectangle) where
  actual := actualFixture
  bridge := Iff.rfl
  variation := ⟨TreeGroupedFillTick.path_rectangle, noFixture, reject_fixture_none⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_fixture_none
  dependence := fixture_depends

def fixtureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    TreeGroupedFillTick.path_rectangle (Realization fixtureSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick.path_rectangle.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick.fixtureFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
