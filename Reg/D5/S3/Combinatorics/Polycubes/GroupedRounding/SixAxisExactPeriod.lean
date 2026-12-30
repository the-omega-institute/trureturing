import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source realizations for the exact six-axis period and the least-tick comparison. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding
open FiniteOddRadiusOnset SixAxisExactPeriod UniformOddRadiusPeriod
open OddPeriodVertexBound (halfPeriod)
open OddRadiusOneExceptionCutoffLowerBound CooperativeFillTime ConvexFillRate

set_option autoImplicit false

private abbrev periodSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => Bool)

private noncomputable def periodReadout : Realization periodSignature :=
  realize periodSignature (fun _ _ p => @decide (PhysicalCommonPeriod 6 p) (Classical.propDecidable _))
    (fun e => nomatch e)

private def neverPeriod : Realization periodSignature :=
  realize periodSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature
  Law R := ∀ p, R.readout () () p = true ↔ 60 ∣ p

private theorem never_rejected : ¬ periodArena.Law neverPeriod := by
  intro law
  exact Bool.noConfusion ((law 60).mpr dvd_rfl)

private theorem period_bridge : (type_of% @physicalCommonPeriod_six_iff_dvd) ↔
    periodArena.Law periodReadout := by
  unfold periodArena periodReadout realize
  change (∀ p, PhysicalCommonPeriod 6 p ↔ 60 ∣ p) ↔
    (∀ p, @decide (PhysicalCommonPeriod 6 p) (Classical.propDecidable _) = true ↔ 60 ∣ p)
  simp only [decide_eq_true_eq]

private theorem period_dependence : ObservationalDependence periodSignature periodReadout := by
  classical
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change @decide (PhysicalCommonPeriod 6 0) (Classical.propDecidable _) ≠
    @decide (PhysicalCommonPeriod 6 1) (Classical.propDecidable _)
  have atZero := (physicalCommonPeriod_six_iff_dvd 0).mpr (dvd_zero 60)
  have atOne : ¬ PhysicalCommonPeriod 6 1 := fun h =>
    (by decide : ¬ 60 ∣ (1 : ℕ)) ((physicalCommonPeriod_six_iff_dvd 1).mp h)
  rw [decide_eq_true atZero, decide_eq_false atOne]
  decide

noncomputable def periodFamily :
    Registration periodArena (type_of% @physicalCommonPeriod_six_iff_dvd) where
  actual := periodReadout
  bridge := period_bridge
  variation := ⟨period_bridge.mp physicalCommonPeriod_six_iff_dvd, neverPeriod, never_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ never_rejected
  dependence := period_dependence

noncomputable def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physicalCommonPeriod_six_iff_dvd) (Realization periodSignature) Unit Unit where
  unitName := Lean.Name.str ``physicalCommonPeriod_six_iff_dvd "__information_unit"
  realizationName := ``periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source periodArena ⟨periodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize periodSignature
    (fun _ _ p => @decide (PhysicalCommonPeriod 6 p) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ gap => gap) (fun e => nomatch e)

private def raised : Realization signature :=
  realize signature (fun _ _ gap => gap + 1) (fun e => nomatch e)

private abbrev physicalArena : Arena where
  signature := signature
  Law value :=
    ∀ {d m : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin 6 ≃ Axis L R)
      (M : Finset (Finset (Fin 6))) (listing : Fin (m + 1) → ↥M),
      (feasibleVectors L R D).Nonempty → 6 ≤ D → ExactCover L R D e M →
      Function.Surjective listing → ∀ n, halfPeriod 6 * smallBound 6 ≤ n →
      ∃ first next,
        IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first ∧
        IsLeast {t | AttainableBy L R (2 * (n + 60) + 1 + 1) D t} next ∧
        physicalGap D M listing (2 * (n + 60) + 1) next =
          value.readout () () (physicalGap D M listing (2 * n + 1) first)

private def cover : Finset (Finset (Fin 6)) := {∅}

private def rows : Fin 1 → ↥cover := fun _ => ⟨∅, by simp [cover]⟩

private theorem complete : Function.Surjective rows := by
  intro r
  have eq : r.val = ∅ := by simpa [cover] using r.property
  exact ⟨0, Subtype.ext eq.symm⟩

private theorem depends : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℤ) ≠ 1; decide⟩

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
  have zero (r : ℕ) : floorGap cover rows r = 0 :=
    MinimalCoverCutoff.Gap.constant_row_floorGap rows complete (fun _ => rfl) r
  rw [FiniteOddRadiusOnset.Gap.physicalGap_eq_floorGap L R D e reachable distanceBound cover
      rows complete exactCover _ _ nextLeast,
    FiniteOddRadiusOnset.Gap.physicalGap_eq_floorGap L R D e reachable distanceBound cover
      rows complete exactCover _ _ firstLeast,
    zero, zero] at bad
  exact (by decide : (0 : ℤ) ≠ 1) bad

def physicalFamily : Registration physicalArena (type_of% @six_axis_period_at_explicit_onset) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@six_axis_period_at_explicit_onset, raised, physical_rejects_raised⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ physical_rejects_raised
  dependence := depends

def physicalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@six_axis_period_at_explicit_onset) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``six_axis_period_at_explicit_onset "__information_unit"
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
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
