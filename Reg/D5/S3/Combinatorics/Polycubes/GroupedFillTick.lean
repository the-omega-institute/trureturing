import D5.S3.Combinatorics.Polycubes.GroupedFillTick
import D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The exact tick readout under interventions on coarse distance. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedFillTick

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.GroupedFillTick
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch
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
  refine ⟨(), 0, 1, ?_⟩
  exact Nat.zero_ne_one

private def singletonRow (j : Fin 4) : Finset (Fin 4) := {j}

private def singletonCover : Finset (Finset (Fin 4)) := Finset.univ.image singletonRow

private def singletonRows (j : Fin 4) : ↥singletonCover :=
  ⟨singletonRow j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private def leftMargins : Fin 4 → ℕ := fun _ => 1
private def rightMargins : Fin 4 → ℕ := fun _ => 2

private def axisNumbering : Fin 4 ≃ Axis leftMargins rightMargins where
  toFun i := ⟨i, by simp [bilateralAxes, leftMargins, rightMargins]⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev tickArena : Arena where
  signature := tickSignature
  Law T := ∀ {d k m : ℕ} (L R : Fin d → ℕ) (D r n : ℕ)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (_hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (_complete : Function.Surjective rows)
    (_hMF : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (_hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S)
    (_hn : AttainableBy L R (r + 1) D n)
    (_hmin : ∀ s, AttainableBy L R (r + 1) D s → n ≤ s),
    rectangleTick (T.readout () () D) r M rows = some n

private theorem reject_tick_zero : ¬ tickArena.Law zeroDistance := by
  intro law
  classical
  let e := coverNumbering leftMargins rightMargins axisNumbering
  let F := (thresholdSigns (marginGap leftMargins rightMargins ∘ e)
    (2 * (5 : ℤ) - baseCapacity leftMargins rightMargins)).image posSet
  let found := (findCover leftMargins rightMargins 5 axisNumbering).1.toFinset
  have rowsFound : found = singletonCover := by decide +kernel
  have rowsCount : singletonCover.card = 4 := by decide +kernel
  have decision := (rectangle_cover_search leftMargins rightMargins 5 axisNumbering).2
  change (found.card ≤ 4 ∧ found ⊆ F ∧ ∀ S ∈ F, ∃ U ∈ found, U ⊆ S) ∨
    (found.card = 5 ∧ ∀ K ⊆ F, (∀ S ∈ F, ∃ U ∈ K, U ⊆ S) → 5 ≤ K.card) at decision
  rw [rowsFound] at decision
  have cover : singletonCover ⊆ F ∧ ∀ S ∈ F, ∃ U ∈ singletonCover, U ⊆ S := by
    rcases decision with small | large
    · exact small.2
    · have impossible := large.1
      omega
  have complete : Function.Surjective singletonRows := by
    intro S
    obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp S.property
    exact ⟨j, Subtype.ext eqn⟩
  let σ : Fin 4 → Bool := fun _ => true
  have feasibleDirection : feasible leftMargins rightMargins 5 σ := by
    unfold feasible
    decide +kernel
  have hne : (feasibleVectors leftMargins rightMargins 5).Nonempty :=
    ⟨signVector leftMargins rightMargins σ, σ, feasibleDirection, rfl⟩
  have hs := signFamily_nonempty leftMargins rightMargins 5 hne
  have hk : (bilateralAxes leftMargins rightMargins).card ≤ 5 := by decide +kernel
  obtain ⟨_, _, _, N, goal, _⟩ := eventual_optimal_fill_period leftMargins rightMargins 5 hk hne
  have minimum := goal 2 (by omega)
  have actual := rectangle_tick_eq leftMargins rightMargins 5 1 (N 2) e hs hk
    singletonCover singletonRows complete cover.1 cover.2 minimum.1 minimum.2
  have seven : rectangleTick 5 1 singletonCover singletonRows = some 7 :=
    four_singletons_tick_two
  have tick : N 2 = 7 := Option.some.inj (actual.symm.trans seven)
  have bad := law leftMargins rightMargins 5 1 (N 2) e hs hk singletonCover singletonRows
    complete cover.1 cover.2 minimum.1 minimum.2
  change rectangleTick 0 1 singletonCover singletonRows = some (N 2) at bad
  rw [tick] at bad
  have rejects : rectangleTick 0 1 singletonCover singletonRows ≠ some 7 := by decide +kernel
  exact rejects bad

def tickFamily : Registration tickArena (type_of% @rectangle_tick_eq) where
  actual := actualDistance
  bridge := Iff.rfl
  variation := ⟨@rectangle_tick_eq, zeroDistance, reject_tick_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_tick_zero
  dependence := tick_depends

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_tick_eq) (Realization tickSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedFillTick.rectangle_tick_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedFillTick.tickFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.GroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 5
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
  Law T := rectangleTick 5 1 singletonCover singletonRows = T.readout () () 7

private theorem reject_fixture_none : ¬ fixtureArena.Law noFixture := by
  intro bad
  change rectangleTick 5 1 singletonCover singletonRows = (none : Option ℕ) at bad
  have exactTick : rectangleTick 5 1 singletonCover singletonRows = some 7 :=
    four_singletons_tick_two
  rw [exactTick] at bad
  contradiction

def fixtureFamily : Registration fixtureArena (type_of% four_singletons_tick_two) where
  actual := actualFixture
  bridge := Iff.rfl
  variation := ⟨four_singletons_tick_two, noFixture, reject_fixture_none⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_fixture_none
  dependence := fixture_depends

def fixtureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    four_singletons_tick_two (Realization fixtureSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedFillTick.four_singletons_tick_two.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedFillTick.fixtureFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.GroupedFillTick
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
end Reg.D5.S3.Combinatorics.Polycubes.GroupedFillTick
