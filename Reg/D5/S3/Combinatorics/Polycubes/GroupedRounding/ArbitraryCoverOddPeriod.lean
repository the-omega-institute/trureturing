import D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the grouped and physical odd-radius comparisons. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes
open CooperativeFillTime ConvexFillRate FillTimePeriodicity IntervalThresholdObstruction
open GroupedRounding.ArbitraryCoverOddPeriod GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.FiniteOddRadiusOnset.ExactCoverReadout
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.OddRadiusOneExceptionCutoffLowerBound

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

private abbrev physicalArena : Arena where
  signature := signature
  Law value := ∀ {d k m : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (listing : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → k ≤ D →
    ExactCover L R D e M → Function.Surjective listing →
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℕ,
      ∀ n ≥ K, ∀ first next,
        IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first →
        IsLeast {t | AttainableBy L R (2 * (n + q) + 1 + 1) D t} next →
        physicalGap D M listing (2 * (n + q) + 1) next =
          value.readout () () (physicalGap D M listing (2 * n + 1) first)

private theorem physical_rejects_raised : ¬ physicalArena.Law raised := by
  intro law
  have threshold : ∃ (w : Fin 4 → ℕ) (q : ℕ),
      ∀ S, (∃ U ∈ cover, U ⊆ S) ↔ winning w q S := by
    refine ⟨fun _ => 0, 0, fun S => ?_⟩
    simp [cover, winning]
  obtain ⟨d, L, R, D, e, reach, distance, exactCover⟩ :=
    (natural_threshold_iff_reachable_cover cover (by simp [cover])).mp threshold
  have cardAxes : (bilateralAxes L R).card = 4 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, N, least, _⟩ :=
    eventual_optimal_fill_period L R D (cardAxes ▸ distance) reach
  obtain ⟨q, _, K, check⟩ := law L R D e cover rows reach distance exactCover complete
  have first := least (2 * K + 1 + 1) (by omega)
  have next := least (2 * (K + q) + 1 + 1) (by omega)
  have bad := check K le_rfl _ _ first next
  have zero (r tick : ℕ) (h : IsLeast {t | AttainableBy L R (r + 1) D t} tick) :
      physicalGap D cover rows r tick = 0 :=
    (physicalGap_eq_floorGap L R D e reach distance cover rows complete exactCover r tick h).trans
      (four_axis_floorGap_eq_zero cover r rows complete)
  rw [zero _ _ next, zero _ _ first] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def physicalFamily : Registration physicalArena (type_of% @physical_gap_eventual_odd_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_gap_eventual_odd_period, raised, physical_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ physical_rejects_raised
  dependence := depends

def physicalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_gap_eventual_odd_period) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``physical_gap_eventual_odd_period "__information_unit"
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "body",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
