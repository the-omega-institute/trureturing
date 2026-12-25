import D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The odd-width recurrence observes the least tick at the shifted width. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open _root_.D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev tickSignature := Reg.Support.SingleDependentReadout.signature (ℕ → ℕ)
  (fun _ => ℕ) (fun _ => ℕ)

private def actualTick : Realization tickSignature :=
  realize tickSignature (fun _ F n => F n) (fun e => nomatch e)

private def shiftedTick : Realization tickSignature :=
  realize tickSignature (fun _ F n => F n + 1) (fun e => nomatch e)

private abbrev tickArena : Arena where
  signature := tickSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
    (bilateralAxes L R).card ≤ D →
    ∀ (M : Finset (Finset (Fin k))), M.Nonempty → M.card ≤ 3 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ,
        (∀ m : ℕ, (T.readout () N (2 * m + 1 + 2) : ℤ) = N (2 * m + 1) + a) ∧
        ∀ w ≥ 3 * (bilateralAxes L R).card *
          denominatorBound ((bilateralAxes L R).card + 1) + 1,
          (N (w + 2) : ℤ) = N w + a

private def left : Fin 1 → ℕ := fun _ => 0
private def right : Fin 1 → ℕ := fun _ => 1
private def numbering : Fin 0 ≃ Axis left right where
  toFun i := Fin.elim0 i
  invFun i := False.elim (by have hi := i.property; simp [bilateralAxes, left] at hi)
  left_inv i := Fin.elim0 i
  right_inv i := False.elim (by have hi := i.property; simp [bilateralAxes, left] at hi)

private theorem shifted_tick_rejected : ¬ tickArena.Law shiftedTick := by
  intro h
  obtain ⟨N, _, a, hshifted, htail⟩ := h left right 1 numbering
    (by decide) {∅} (by decide) (by decide) (by decide) (by decide)
  have h₁ := hshifted 0
  have h₂ := htail 1 (by decide)
  change ((N 3 + 1 : ℕ) : ℤ) = N 1 + a at h₁
  change (N 3 : ℤ) = N 1 + a at h₂
  omega

def tickFamily : Registration tickArena (type_of% @common_step_two) where
  actual := actualTick
  bridge := Iff.rfl
  variation := ⟨@common_step_two, shiftedTick, shifted_tick_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_tick_rejected
  dependence := fun _ => ⟨id, 0, 1, by simp [actualTick, tickSignature, realize]⟩

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_step_two) (Realization tickSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift.common_step_two "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift.tickFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tickArena⟩
  objectArena := .source ⟨tickArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tickArena ⟨tickFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tickSignature (fun _ F n => F n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
    definition := none
    coordinates := #[12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "arg", "body", "fn", "arg",
        "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev stepSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def doubledStep : Realization stepSignature :=
  realize stepSignature (fun _ _ n => 2 * n) (fun e => nomatch e)

private def offsetStep : Realization stepSignature :=
  realize stepSignature (fun _ _ n => 2 * n + 1) (fun e => nomatch e)

private abbrev stepArena : Arena where
  signature := stepSignature
  Law reader := ∀ q : ℕ, IsThreeRowCommonWidthShift q ↔
    ∃ n : ℕ, q = reader.readout () () n

private theorem rejects_offset_step : ¬ stepArena.Law offsetStep := by
  intro h
  obtain ⟨n, hn⟩ := (h 2).mp ((common_width_shift_iff 2).mpr ⟨1, by decide⟩)
  change 2 = 2*n + 1 at hn
  omega

def stepFamily : Registration stepArena (type_of% @common_width_shift_iff) where
  actual := doubledStep
  bridge := Iff.rfl
  variation := ⟨@common_width_shift_iff, offsetStep, rejects_offset_step⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_offset_step
  dependence := fun _ => ⟨(), 0, 1, by
    change (0 : ℕ) ≠ 2
    decide⟩

def stepRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_width_shift_iff) (Realization stepSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift.common_width_shift_iff
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift.stepFamily
  realizationSource := none
  generated := false
  arena := .source ⟨stepArena⟩
  objectArena := .source ⟨stepArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source stepArena ⟨stepFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stepSignature (fun _ _ n => 2 * n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThreeRowCommonWidthShift
