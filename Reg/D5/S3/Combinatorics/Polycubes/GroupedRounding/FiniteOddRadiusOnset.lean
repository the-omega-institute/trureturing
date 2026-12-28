import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read the proposed cutoff as the lower endpoint of the finite test window. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CooperativeFillTime ConvexFillRate FillTimePeriodicity GroupedFillTick IntervalGroupedScore
open IntervalRowFiber IntervalThresholdObstruction MembershipParityFill OddBoundaryCapacity
open OrderedFillProbe
open OddRadiusOneExceptionCutoffLowerBound OddRadiusOneExceptionEventual LeanInformationAudit
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ cut => cut) (fun e => nomatch e)

private def zeroEndpoint : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ k cut, PhysicalCutoff k cut ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      NaturalThreshold M → m + 1 = M.card → M.card ≤ 4 * k - 2 → Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, V.readout () () cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r)

private theorem upper_cutoff (k : ℕ) : PhysicalCutoff k (32 * k + 48) :=
  (uniform_physical_cutoff_iff_finite_window k _).mpr (by
    intro M m rows exception threshold length small bij regular varies r lower upper odd
    omega)

private theorem zero_cutoff_fails : ¬ PhysicalCutoff 8 0 := by
  intro cutoff
  obtain ⟨model, _⟩ := OddBlockThresholdModel.weighted_cover_exists 1
  have nonempty : model.cover.Nonempty := ⟨(model.rows 0).val, (model.rows 0).property⟩
  have threshold : NaturalThreshold model.cover := by
    refine ⟨model.weights, 29 * (2 * 1 + 1), fun S => ?_⟩
    change (∃ U ∈ model.cover, U ⊆ S) ↔ 29 * (2 * 1 + 1) ≤ ∑ i ∈ S, model.weights i
    rw [← model.wins S]
    constructor
    · rintro ⟨U, member, subset⟩
      obtain ⟨j, same⟩ := model.complete ⟨U, member⟩
      exact ⟨j, (congrArg Subtype.val same).symm ▸ subset⟩
    · rintro ⟨j, subset⟩
      exact ⟨_, (model.rows j).property, subset⟩
  obtain ⟨d, L, R, D, e, reachable, distanceBound, cover⟩ :=
    (natural_threshold_iff_reachable_cover model.cover nonempty).mp threshold
  have cardinal : (bilateralAxes L R).card = 8 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  have axesBound : (bilateralAxes L R).card ≤ D := cardinal ▸ distanceBound
  have signs := signFamily_nonempty L R D reachable
  obtain ⟨_, _, _, N, hN, _⟩ := eventual_optimal_fill_period L R D axesBound reachable
  have agree (r : ℕ) : physicalGap D model.cover model.rows r (N (r+1)) =
      floorGap model.cover model.rows r :=
    physical_gap_eq_grouped_gap L R D e signs axesBound model.cover model.rows model.complete
      (fun U hu => (cover U).mp ⟨U, hu, Subset.rfl⟩) (fun S hs => (cover S).mpr hs)
      r _ (hN (r+1) (by omega))
  have same := cutoff d L R D e model.cover 4 model.rows model.exception reachable distanceBound cover
    model.complete model.regular model.varies 1 (by decide) (by decide) (N 2) (N 6)
    (hN 2 (by decide)) (hN 6 (by decide))
  rw [agree 5, agree 1] at same
  have atOne : floorGap model.cover model.rows 1 = 0 := by
    unfold floorGap
    rw [model.gridOptimum 0, (model.realOptimum 0).csSup_eq]
    norm_num [OddBlockThresholdModel.gridBest, OddBlockThresholdModel.realBest]
  have atFive : floorGap model.cover model.rows 5 = 1 := by
    unfold floorGap
    rw [model.gridOptimum 2, (model.realOptimum 2).csSup_eq]
    norm_num [OddBlockThresholdModel.gridBest, OddBlockThresholdModel.realBest]
  rw [atOne, atFive] at same
  omega

private theorem reject_constant_zero : ¬ arena.Law zeroEndpoint := by
  intro law
  have checksFromZero := (law 8 (32 * 8 + 48)).mp (upper_cutoff 8)
  exact zero_cutoff_fails ((uniform_physical_cutoff_iff_finite_window 8 0).mpr checksFromZero)

def cutoffFamily : Registration arena (type_of% @uniform_physical_cutoff_iff_finite_window) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_physical_cutoff_iff_finite_window, zeroEndpoint, reject_constant_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_constant_zero
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_physical_cutoff_iff_finite_window) (Realization signature) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
    "uniform_physical_cutoff_iff_finite_window") "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset.cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cut => cut) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
