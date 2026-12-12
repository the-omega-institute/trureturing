import D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Branch (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p x => pressure p x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : Branch,
      let observe := R.readout () p
      0 ≤ p.slopeSq →
      (∀ x > 0, 1 ≤ p.rest x ∧ (p.rest x)^2 - (p.rest x)⁻¹ = x^2 * p.slopeSq) →
      (∀ x > 0, HasDerivAt observe (-9 / (x^2 * (p.rest x)^2)) x) ∧
      ∀ x y, 0 < x → 0 < y → |observe y - observe x| ≤ 9 * |y⁻¹ - x⁻¹|

private abbrev sample : Branch where
  slopeSq := 0
  rest := fun _ => 1

private theorem sample_law :
    ∀ x > 0, 1 ≤ sample.rest x ∧ (sample.rest x)^2 - (sample.rest x)⁻¹ =
      x^2 * sample.slopeSq := by
  intro x _
  norm_num [sample]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := (h sample (by norm_num [sample]) sample_law).1 1 (by norm_num)
  change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-9 / ((1 : ℝ)^2 * (1 : ℝ)^2)) 1 at hbad
  have hz := hbad.unique (hasDerivAt_const (1 : ℝ) (0 : ℝ))
  norm_num at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 1, 2, ?_⟩
  change pressure sample 1 ≠ pressure sample 2
  norm_num [pressure, sample]

def source : Registration arena (type_of% @derivative_and_reciprocal_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@derivative_and_reciprocal_bound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derivative_and_reciprocal_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure.derivative_and_reciprocal_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => pressure p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.ScaledRadiationPressure
