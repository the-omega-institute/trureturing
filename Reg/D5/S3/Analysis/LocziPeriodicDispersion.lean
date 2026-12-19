import D5.S3.Analysis.LocziPeriodicDispersion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The coefficient inequality reads the weighted second moment of the string potential. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace Reg.D5.S3.Analysis.LocziPeriodicDispersion

open _root_.D5.S3.Analysis.LocziPeriodicDispersion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℝ → ℝ) (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w v => ∫ x in (0 : ℝ)..1, w x * v x ^ 2) (fun e => nomatch e)

private def negativeMoment : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {w v p : ℝ → ℝ}, LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
      (∫ x in (0 : ℝ)..1, w x) = 1 → Function.Periodic v 1 →
      (∫ x in (0 : ℝ)..1, v x) = 0 →
      (∀ x, HasDerivAt v (p x) x) →
      (∀ a b : ℝ, p b - p a = ∫ x in a..b, 1 - w x) →
      ∀ r₁ r₂ : ℝ,
        r₁ = -(∫ x in (0 : ℝ)..1, p x ^ 2) →
        r₂ = 2 * (∫ x in (0 : ℝ)..1, p x ^ 2) ^ 2 -
          3 * (∫ x in (0 : ℝ)..1, v x ^ 2) - R.readout () w v →
        r₂ ≤ (2 / 5) * r₁ ^ 2 ∧ (r₂ = (2 / 5) * r₁ ^ 2 ↔ w =ᵐ[volume] fun _ => 1)

private theorem negativeMoment_fails : ¬ arena.Law negativeMoment := by
  intro h
  have hbad := @h (fun _ => 1) (fun _ => 0) (fun _ => 0) (locallyIntegrable_const 1)
    (Filter.Eventually.of_forall fun _ => zero_lt_one) (by norm_num [intervalIntegral.integral_const])
    (fun _ => rfl) (by simp) (fun x => hasDerivAt_const x (0 : ℝ))
    (fun _ _ => by simp) 0 1
    (by simp) (by norm_num [negativeMoment, realize])
  have hle := hbad.1
  norm_num at hle

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, ?_⟩
  norm_num [actual, realize, intervalIntegral.integral_const]

def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, negativeMoment, negativeMoment_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual negativeMoment negativeMoment_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.LocziPeriodicDispersion.result.__information_unit
  realizationName := `Reg.D5.S3.Analysis.LocziPeriodicDispersion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ w v => ∫ x in (0 : ℝ)..1, w x * v x ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.LocziPeriodicDispersion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analysis.LocziPeriodicDispersion
