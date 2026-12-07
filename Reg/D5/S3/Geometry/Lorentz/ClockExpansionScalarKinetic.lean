import D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Coefficients (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p k => shiftStiffness p k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def kineticLaw (R : Realization signature) : Prop :=
  ∀ (p : Coefficients) (k : ℝ)
    (_hm : 0 < p.planckSq) (_ha : 0 < p.acceleration) (_hc : 0 < p.clock)
    (_hD : 0 < p.expansion) (_hk : 0 < k)
    (_window : |(2 / 3) * p.planckSq * (p.shear - p.expansion)| * k ^ 2 < p.rods),
    let value := kinetic p k 1 0 (-3 * p.mixing)
    ∃ lapse shift : ℝ,
      value lapse shift =
        -3 * p.planckSq * p.expansion -
          (2 * p.planckSq * p.expansion * k) ^ 2 / (2 * R.readout () p k) ∧
      value lapse shift < -3 * p.planckSq * p.expansion ∧
      ∀ lapse' shift' : ℝ, value lapse shift ≤ value lapse' shift' ∧
        (value lapse shift = value lapse' shift' → lapse' = lapse ∧ shift' = shift)

private abbrev arena : Arena := ⟨signature, kineticLaw⟩

private def fixture : Coefficients :=
  { planckSq := 1, shear := 1, expansion := 1, acceleration := 1,
    clock := 1, rods := 1, mixing := 1 }

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨lapse, shift, eq, lt, _⟩ := h fixture 1
    (by norm_num [fixture]) (by norm_num [fixture]) (by norm_num [fixture])
    (by norm_num [fixture]) (by norm_num) (by norm_num [fixture])
  have erasedValue : erased.readout () fixture 1 = 0 := rfl
  rw [erasedValue] at eq
  norm_num [fixture] at eq lt
  exact (ne_of_lt lt) eq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fixture, 0, 1, ?_⟩
  change shiftStiffness fixture 0 ≠ shiftStiffness fixture 1
  have zeroValue : shiftStiffness fixture 0 = 1 := by
    change (1 : ℝ) + (2 / 3) * 1 * (1 - 1) * 0 ^ 2 +
      1 * (1 * 1 * 0 ^ 2) * (1 * 0) ^ 2 / (1 + 1 * 1 * 0 ^ 2) = 1
    norm_num
  have oneValue : shiftStiffness fixture 1 = 3 / 2 := by
    change (1 : ℝ) + (2 / 3) * 1 * (1 - 1) * 1 ^ 2 +
      1 * (1 * 1 * 1 ^ 2) * (1 * 1) ^ 2 / (1 + 1 * 1 * 1 ^ 2) = 3 / 2
    norm_num
  rw [zeroValue, oneValue]
  norm_num

def source : Registration arena (type_of% @negative_constrained_kinetic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_constrained_kinetic, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@negative_constrained_kinetic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic.negative_constrained_kinetic.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => shiftStiffness p k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic
