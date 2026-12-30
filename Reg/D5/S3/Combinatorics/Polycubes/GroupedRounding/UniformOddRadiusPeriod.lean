import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Realizations for the grouped floor gap and the physical least-tick gap. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes
open GroupedRounding.UniformOddRadiusPeriod GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open CooperativeFillTime ConvexFillRate
open private FiniteOddRadiusOnset.physicalGap_eq_floorGap from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
open private MinimalCoverCutoff.constant_row_floorGap from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff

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
  Law value :=
    ∀ (k : ℕ) (M : Finset (Finset (Fin k))) (m : ℕ) (listing : Fin (m + 1) → ↥M),
      Function.Surjective listing → ∀ n ≥ halfPeriod k * smallBound k,
      floorGap M listing (2 * (n + halfPeriod k) + 1) =
        value.readout () () (floorGap M listing (2 * n + 1))

private theorem grouped_rejects_raised : ¬ groupedArena.Law raised := by
  intro law
  have bad := law 4 cover 0 rows complete _ le_rfl
  rw [four_axis_floorGap_eq_zero cover _ rows complete,
    four_axis_floorGap_eq_zero cover _ rows complete] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def groupedFamily : Registration groupedArena (type_of% @explicit_common_odd_onset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@explicit_common_odd_onset, raised, grouped_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grouped_rejects_raised
  dependence := depends

def groupedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@explicit_common_odd_onset) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``explicit_common_odd_onset "__information_unit"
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
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev physicalArena : Arena where
  signature := signature
  Law value :=
    ∀ {d k m : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
      (M : Finset (Finset (Fin k))) (listing : Fin (m + 1) → ↥M),
      (feasibleVectors L R D).Nonempty → k ≤ D → ExactCover L R D e M →
      Function.Surjective listing → ∀ n, halfPeriod k * smallBound k ≤ n →
      ∃ first next,
        IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first ∧
        IsLeast {t | AttainableBy L R (2 * (n + halfPeriod k) + 1 + 1) D t} next ∧
        physicalGap D M listing (2 * (n + halfPeriod k) + 1) next =
          value.readout () () (physicalGap D M listing (2 * n + 1) first)

private theorem cover_threshold : NaturalThreshold cover := by
  refine ⟨fun _ => 0, 0, fun S => ?_⟩
  simp [cover, IntervalThresholdObstruction.winning]

private theorem physical_rejects_raised : ¬ physicalArena.Law raised := by
  intro law
  obtain ⟨d, L, R, D, e, reachable, distanceBound, exactCover⟩ :=
    (natural_threshold_iff_reachable_cover cover ⟨∅, by simp [cover]⟩).mp cover_threshold
  obtain ⟨first, next, firstLeast, nextLeast, bad⟩ :=
    law L R D e cover rows reachable distanceBound exactCover complete _ le_rfl
  change physicalGap D cover rows _ next =
    physicalGap D cover rows _ first + 1 at bad
  rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable distanceBound cover
      rows complete exactCover _ _ nextLeast,
    FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable distanceBound cover
      rows complete exactCover _ _ firstLeast,
    four_axis_floorGap_eq_zero cover _ rows complete,
    four_axis_floorGap_eq_zero cover _ rows complete] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def physicalFamily : Registration physicalArena (type_of% @explicit_common_physical_onset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@explicit_common_physical_onset, raised, physical_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ physical_rejects_raised
  dependence := depends

def physicalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@explicit_common_physical_onset) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``explicit_common_physical_onset "__information_unit"
  realizationName := ``physicalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨physicalArena⟩
  objectArena := .source ⟨physicalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source physicalArena ⟨physicalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem physical_period_from_onset (k : ℕ) : PhysicalCommonPeriod k (halfPeriod k) := by
  refine ⟨halfPeriod k * smallBound k, ?_⟩
  intro d L R D e M m listing reachable enough exactCover full n hn first next firstLeast nextLeast
  obtain ⟨first', next', firstLeast', nextLeast', eq⟩ :=
    explicit_common_physical_onset L R D e M listing reachable enough exactCover full n hn
  rw [firstLeast.unique firstLeast', nextLeast.unique nextLeast']
  exact eq

private abbrev sortedArena : Arena where
  signature := signature
  Law value := ∀ k p, PhysicalCommonPeriod k p ↔
    (∀ (M : Finset (Finset (Fin k))), M.Nonempty →
      IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
      ∀ (w : Fin k → ℕ) (quota : ℕ), Antitone w →
      (∀ S, (∃ U ∈ M, U ⊆ S) ↔ IntervalThresholdObstruction.winning w quota S) →
      ∃ (m : ℕ) (listing : Fin (m + 1) → ↥M), Function.Bijective listing ∧
        ∀ n, halfPeriod k * smallBound k ≤ n →
          n < halfPeriod k * smallBound k + halfPeriod k →
          floorGap M listing (2 * (n + p) + 1) =
            value.readout () () (floorGap M listing (2 * n + 1)))

private theorem sorted_rejects_raised : ¬ sortedArena.Law raised := by
  intro law
  have anti : IsAntichain (· ⊆ ·) (↑cover : Set (Finset (Fin 4))) := by
    intro A hA B hB distinct _
    simp only [Finset.mem_coe, cover, Finset.mem_singleton] at hA hB
    exact distinct (hA.trans hB.symm)
  have represents (S : Finset (Fin 4)) :
      (∃ U ∈ cover, U ⊆ S) ↔ IntervalThresholdObstruction.winning (fun _ => 0) 0 S := by
    simp [cover, IntervalThresholdObstruction.winning]
  obtain ⟨m, listing, bij, check⟩ := (law 4 (halfPeriod 4)).mp
    (physical_period_from_onset 4) cover ⟨∅, by simp [cover]⟩ anti (fun _ => 0) 0
      (fun _ _ _ => le_rfl) represents
  have positive : 0 < halfPeriod 4 := by decide +kernel
  have bad := check _ le_rfl (Nat.lt_add_of_pos_right positive)
  rw [four_axis_floorGap_eq_zero cover _ listing bij.surjective,
    four_axis_floorGap_eq_zero cover _ listing bij.surjective] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def sortedFamily :
    Registration sortedArena (type_of% @physical_common_period_iff_sorted_threshold_window) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_common_period_iff_sorted_threshold_window, raised, sorted_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sorted_rejects_raised
  dependence := depends

private abbrev sixAxisArena : Arena where
  signature := signature
  Law value := ∃ K : ℕ, ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 6 ≃ Axis L R)
    (M : Finset (Finset (Fin 6))) (m : ℕ) (listing : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → 6 ≤ D → ExactCover L R D e M →
    Function.Surjective listing → ∀ n ≥ K, ∀ first next,
    IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first →
    IsLeast {t | AttainableBy L R (2 * (n + 360360) + 1 + 1) D t} next →
    physicalGap D M listing (2 * (n + 360360) + 1) next =
      value.readout () () (physicalGap D M listing (2 * n + 1) first)

private theorem six_axis_rejects_raised : ¬ sixAxisArena.Law raised := by
  rintro ⟨K, law⟩
  let M : Finset (Finset (Fin 6)) := {∅}
  have empty_mem : ∅ ∈ M := by simp [M]
  let listing : Fin 1 → ↥M := fun _ => ⟨∅, empty_mem⟩
  have full : Function.Surjective listing := by
    intro S
    have eq : S.val = ∅ := Finset.mem_singleton.mp S.property
    exact ⟨0, Subtype.ext eq.symm⟩
  have threshold : NaturalThreshold M := by
    exact ⟨fun _ => 0, 0, fun S => by simp [M, IntervalThresholdObstruction.winning]⟩
  obtain ⟨d, L, R, D, e, reachable, enough, exactCover⟩ :=
    (natural_threshold_iff_reachable_cover M ⟨∅, empty_mem⟩).mp threshold
  have count : (bilateralAxes L R).card = 6 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, leastTick, _⟩ := optimal_fill_rate L R D (count ▸ enough) reachable
  have first := leastTick (2 * K + 1 + 1) (by omega)
  have next := leastTick (2 * (K + 360360) + 1 + 1) (by omega)
  have firstLeast : IsLeast {t | AttainableBy L R (2 * K + 1 + 1) D t} _ :=
    ⟨first.1, first.2.1⟩
  have nextLeast : IsLeast {t | AttainableBy L R (2 * (K + 360360) + 1 + 1) D t} _ :=
    ⟨next.1, next.2.1⟩
  have zero (r : ℕ) : floorGap M listing r = 0 :=
    MinimalCoverCutoff.constant_row_floorGap listing full (fun _ => rfl) r
  have bad := law d L R D e M 0 listing reachable enough exactCover full K le_rfl
    _ _ firstLeast nextLeast
  change physicalGap D M listing _ _ = physicalGap D M listing _ _ + 1 at bad
  rw [FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M listing
      full exactCover _ _ nextLeast,
    FiniteOddRadiusOnset.physicalGap_eq_floorGap L R D e reachable enough M listing
      full exactCover _ _ firstLeast, zero, zero] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def sixAxisFamily : Registration sixAxisArena (type_of% six_axis_physical_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨six_axis_physical_period, raised, six_axis_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ six_axis_rejects_raised
  dependence := depends

def sortedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_common_period_iff_sorted_threshold_window) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``physical_common_period_iff_sorted_threshold_window "__information_unit"
  realizationName := ``sortedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sortedArena⟩
  objectArena := .source ⟨sortedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sortedArena ⟨sortedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
    definition := some {
      owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
      name := ``SortedThresholdWindow
      path := #["body", "body", "arg"] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sixAxisAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    six_axis_physical_period (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``six_axis_physical_period "__information_unit"
  realizationName := ``sixAxisFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sixAxisArena⟩
  objectArena := .source ⟨sixAxisArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sixAxisArena ⟨sixAxisFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
    definition := some {
      owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
      name := ``PhysicalCommonPeriod
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
