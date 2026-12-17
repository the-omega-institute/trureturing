import D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

/-! Audit the schedulability of finite period families at density 13/12. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

namespace threshold

universe u

abbrev signature : Signature.{u + 1, u, 0, 0, 0} :=
  ScheduleReadout.signature (fun α : Type u => α → ℕ)

noncomputable def actual : Realization signature.{u} :=
  ScheduleReadout.actual (fun α : Type u => α → ℕ) (fun _ periods => periods)

def rejected : Realization signature.{u} := ScheduleReadout.rejected _

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {α : Type u} [inst : Fintype α] (p : α → ℕ),
    (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 3 → (13 / 12 : ℚ) ≤ density p →
    R.readout () α p = true

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hcard : (Finset.univ.image (fun _ : ULift.{u} (Fin 2) => 1)).card ≤ 3 := by
    have hsubset : Finset.univ.image (fun _ : ULift.{u} (Fin 2) => 1) ⊆ ({1} : Finset ℕ) := by
      rw [Finset.image_subset_iff]
      simp
    exact (Finset.card_le_card hsubset).trans (by simp)
  have hden : (13 / 12 : ℚ) ≤ density (fun _ : ULift.{u} (Fin 2) => 1) := by
    norm_num [density]
  have hfalse := h (fun _ : ULift.{u} (Fin 2) => 1) (fun _ => by decide) hcard hden
  exact Bool.noConfusion hfalse

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let p := fun _ : ULift.{u} (Fin 1) => 1
  let q := fun _ : ULift.{u} (Fin 1) => 2
  refine ⟨ULift.{u} (Fin 1), p, q, ?_⟩
  exact ScheduleReadout.distinguish (ScheduleReadout.constant_one (⟨0⟩ : ULift.{u} (Fin 1))) (ScheduleReadout.constant_large
    (by simp : Fintype.card (ULift.{u} (Fin 1)) < 2))

noncomputable def family : Registration arena.{u} (type_of% @three_period_threshold.{u}) where
  actual := actual
  bridge := by
    simp [arena, actual, ScheduleReadout.actual, realize, ScheduleReadout.readout]
  variation := ⟨by
    intro α inst p hp hc hd
    exact ScheduleReadout.readout_true (three_period_threshold p hp hc hd), rejected, rejected_law⟩
  sensitivity := ScheduleReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_period_threshold.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.three_period_threshold.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound.threshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end threshold

end Reg.D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound
