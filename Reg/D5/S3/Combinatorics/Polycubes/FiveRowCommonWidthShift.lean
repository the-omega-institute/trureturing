import D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The odd-width recurrence observes the least tick at the shifted width. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
open _root_.D5.S3.Combinatorics.Polycubes.FiveRowSharpness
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
    ∀ (M : Finset (Finset (Fin k))), M.Nonempty → M.card ≤ 5 →
    M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet →
    (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) →
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      ∃ a : ℤ,
        (∀ m : ℕ, (T.readout () N (2 * m + 1 + 12) : ℤ) = N (2 * m + 1) + a) ∧
        ∀ w ≥ 3 * (bilateralAxes L R).card *
          denominatorBound ((bilateralAxes L R).card + 1) + 1,
          (N (w + 12) : ℤ) = N w + a

private theorem shifted_tick_rejected : ¬ tickArena.Law shiftedTick := by
  intro h
  obtain ⟨N, _, a, hshifted, htail⟩ := h exampleLeftMargins exampleRightMargins 10 exampleAxes
    (by decide) exampleCover (by decide) (by decide) (by decide) (by decide)
  let K := 3 * (bilateralAxes exampleLeftMargins exampleRightMargins).card *
    denominatorBound ((bilateralAxes exampleLeftMargins exampleRightMargins).card + 1) + 1
  have h₁ := hshifted K
  have h₂ := htail (2 * K + 1) (show K ≤ 2 * K + 1 by omega)
  change ((N (2 * K + 1 + 12) + 1 : ℕ) : ℤ) = N (2 * K + 1) + a at h₁
  omega

def tickFamily : Registration tickArena (type_of% @common_step_twelve) where
  actual := actualTick
  bridge := Iff.rfl
  variation := ⟨@common_step_twelve, shiftedTick, shifted_tick_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_tick_rejected
  dependence := fun _ => ⟨id, 0, 1, by simp [actualTick, tickSignature, realize]⟩

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@common_step_twelve) (Realization tickSignature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift.common_step_twelve "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift.tickFamily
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
    owner := `D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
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

end
end Reg.D5.S3.Combinatorics.Polycubes.FiveRowCommonWidthShift
