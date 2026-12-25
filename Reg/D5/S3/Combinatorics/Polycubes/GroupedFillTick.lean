import D5.S3.Combinatorics.Polycubes.GroupedFillTick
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
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private structure TickInput where
  axes : ℕ
  otherRows : ℕ
  radius : ℕ
  cover : Finset (Finset (Fin axes))
  rows : Fin (otherRows + 1) → ↥cover

private abbrev tickSignature :=
  Reg.Support.SingleDependentReadout.signature TickInput (fun _ => ℕ) (fun _ => Option ℕ)

private def observeTick : Realization tickSignature :=
  realize tickSignature
    (fun _ c D => rectangleTick D c.radius c.cover c.rows) (fun e => nomatch e)

private def noTick : Realization tickSignature :=
  realize tickSignature (fun _ _ _ => none) (fun e => nomatch e)

private def emptyCover : Finset (Finset (Fin 0)) := {∅}

private def emptyRows (_ : Fin 1) : ↥emptyCover := ⟨∅, by simp [emptyCover]⟩

private def emptyInput : TickInput := ⟨0, 0, 0, emptyCover, emptyRows⟩

private theorem tick_depends : ObservationalDependence tickSignature observeTick := by
  intro _
  refine ⟨emptyInput, 0, 1, ?_⟩
  change rectangleTick 0 0 emptyCover emptyRows ≠ rectangleTick 1 0 emptyCover emptyRows
  decide +kernel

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
    T.readout () ⟨k, m, r, M, rows⟩ D = some n

private theorem reject_tick_none : ¬ tickArena.Law noTick := by
  intro law
  classical
  let L : Fin 0 → ℕ := Fin.elim0
  let e : Fin 0 ≃ Axis L L := Equiv.equivOfIsEmpty _ _
  let σ : Fin 0 → Bool := Fin.elim0
  have hs : (signFamily L L 0).Nonempty :=
    ⟨reversedSign L L σ, mem_signFamily.mpr ⟨σ, Nat.zero_le _, rfl⟩⟩
  have hk : (bilateralAxes L L).card ≤ 0 := by simp [bilateralAxes]
  have complete : Function.Surjective emptyRows := by
    intro s
    exact ⟨0, Subtype.ext (Finset.mem_singleton.mp s.property).symm⟩
  have hsub : emptyCover ⊆
      (thresholdSigns (marginGap L L ∘ e) (2 * (0 : ℤ) - baseCapacity L L)).image posSet := by
    intro S hS
    have hzero : S = ∅ := Finset.mem_singleton.mp hS
    subst S
    let s : Fin 0 → ℤ := Fin.elim0
    refine Finset.mem_image.mpr ⟨s, (mem_thresholdSigns _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact i.elim0
    · simp [baseCapacity, weighted]
    · simp [posSet]
  have hcover : ∀ S ∈
      (thresholdSigns (marginGap L L ∘ e) (2 * (0 : ℤ) - baseCapacity L L)).image posSet,
        ∃ U ∈ emptyCover, U ⊆ S :=
    fun _ _ => ⟨∅, by simp [emptyCover], Finset.empty_subset _⟩
  have level : gridLevel (signFamily L L 0) hs 0 = 0 := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin (signFamily L L 0) hs (r := 0))))
    change probeMin (signFamily L L 0) hs t = gridLevel (signFamily L L 0) hs 0 at ht
    have bound := probeMin_bound _ hs (signFamily_coeff L L 0) t
    rw [← ht]
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa using bound) (abs_nonneg _)
  have attainable : AttainableBy L L 1 0 0 :=
    (exact_timing_inequality L L 0 0 0 hk hs).mpr (by simp [level])
  have bad := law L L 0 0 0 e hs hk emptyCover emptyRows complete hsub hcover attainable
    (fun _ _ => Nat.zero_le _)
  change (none : Option ℕ) = some 0 at bad
  contradiction

def tickFamily : Registration tickArena (type_of% @rectangle_tick_eq) where
  actual := observeTick
  bridge := Iff.rfl
  variation := ⟨@rectangle_tick_eq, noTick, reject_tick_none⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_tick_none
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
  readout := some (realize tickSignature
    (fun _ c D => rectangleTick D c.radius c.cover c.rows) (fun e => nomatch e))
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
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def singletonRow (j : Fin 4) : Finset (Fin 4) := {j}

private def singletonCover : Finset (Finset (Fin 4)) := Finset.univ.image singletonRow

private def singletonRows (j : Fin 4) : ↥singletonCover :=
  ⟨singletonRow j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private def fixtureInput : TickInput := ⟨4, 3, 1, singletonCover, singletonRows⟩

private abbrev fixtureArena : Arena where
  signature := tickSignature
  Law T := T.readout () fixtureInput 5 = some 7

private theorem reject_fixture_none : ¬ fixtureArena.Law noTick := by
  intro bad
  change (none : Option ℕ) = some 7 at bad
  contradiction

def fixtureFamily : Registration fixtureArena (type_of% four_singletons_tick_two) where
  actual := observeTick
  bridge := Iff.rfl
  variation := ⟨four_singletons_tick_two, noTick, reject_fixture_none⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_fixture_none
  dependence := tick_depends

def fixtureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    four_singletons_tick_two (Realization tickSignature) Unit Unit where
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
  readout := some (realize tickSignature
    (fun _ c D => rectangleTick D c.radius c.cover c.rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedFillTick
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedFillTick
