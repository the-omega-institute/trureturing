import D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

/-! Audit the schedulability conclusion by varying the residual periods. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

namespace cutoff

universe u

private abbrev Params := (_ : Type u) × (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ

abbrev signature : Signature.{u + 1, u, 0, 0, 0} :=
  ScheduleReadout.signature (fun p : Params.{u} => p.1 → ℕ)

noncomputable def actual : Realization signature.{u} :=
  realize signature
    (fun _ ⟨_, a, b, x, y⟩ periods =>
      ScheduleReadout.readout (Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) periods)))
    (fun e => nomatch e)

def rejected : Realization signature.{u} := ScheduleReadout.rejected _

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {β : Type u} [inst : Fintype β] {a b x y : ℕ},
    a < b → b ≤ 14 → 0 < x → 0 < y → ∀ (p : β → ℕ),
    (∀ i, 35 ≤ p i) → (Finset.univ.image p).card ≤ 2 →
    (139 / 120 : ℚ) ≤ density
      (Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) p)) →
    R.readout () ⟨β, a, b, x, y⟩ p = true

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let p := fun _ : ULift.{u} (Fin 1) => 35
  have hc : (Finset.univ.image p).card ≤ 2 := by
    have hsubset : Finset.univ.image p ⊆ ({35} : Finset ℕ) := by
      rw [Finset.image_subset_iff]
      simp [p]
    exact (Finset.card_le_card hsubset).trans (by simp)
  have hd : (139 / 120 : ℚ) ≤
      density (Sum.elim (fun _ : Fin 1 => 1) (Sum.elim (fun _ : Fin 1 => 2) p)) := by
    norm_num [density_sum_team, density, p]
  have hfalse := h (a := 1) (b := 2) (x := 1) (y := 1)
    (by decide) (by decide) (by decide) (by decide) p (fun _ => by decide) hc hd
  exact Bool.noConfusion hfalse

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let β := ULift.{u} (Fin 1)
  let p := fun _ : β => 1
  let q := fun _ : β => 4
  refine ⟨⟨β, 4, 4, 1, 1⟩, p, q, ?_⟩
  have hp : Schedulable
      (Sum.elim (fun _ : Fin 1 => 4) (Sum.elim (fun _ : Fin 1 => 4) p)) :=
    cover_of_selection (Sum.inr ∘ Sum.inr) (fun _ => le_rfl)
      (ScheduleReadout.constant_one ⟨0⟩) (Sum.inr_injective.comp Sum.inr_injective)
  have hq : ¬ Schedulable
      (Sum.elim (fun _ : Fin 1 => 4) (Sum.elim (fun _ : Fin 1 => 4) q)) := by
    have hconst : Sum.elim (fun _ : Fin 1 => 4) (Sum.elim (fun _ : Fin 1 => 4) q) =
        (fun _ : Fin 1 ⊕ Fin 1 ⊕ β => 4) := by
      funext j
      rcases j with j | j | j <;> rfl
    rw [hconst]
    exact ScheduleReadout.constant_large (by simp [β])
  exact ScheduleReadout.distinguish hp hq

noncomputable def family : Registration arena.{u}
    (type_of% @cover_of_second_period_le_fourteen_of_tail_ge_thirty_five.{u}) where
  actual := actual
  bridge := by
    simp [arena, actual, realize, ScheduleReadout.readout]
  variation := ⟨by
    intro β inst a b x y hab hb14 hx hy p hp hcard hd
    exact ScheduleReadout.readout_true
      (cover_of_second_period_le_fourteen_of_tail_ge_thirty_five hab hb14 hx hy p hp hcard hd),
    rejected, rejected_law⟩
  sensitivity := ScheduleReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cover_of_second_period_le_fourteen_of_tail_ge_thirty_five.{u})
    (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.cover_of_second_period_le_fourteen_of_tail_ge_thirty_five.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff.cutoff.family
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
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end cutoff
end Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff
