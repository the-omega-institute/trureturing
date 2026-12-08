import D5.S3.Geometry.Lorentz.RotatingStringEnergy
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the endpoint tension lower bound of a conserved rotating string. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.RotatingStringEnergy
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.RotatingStringEnergy

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ mu => mu) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private def stringLaw (R : Realization signature) : Prop :=
  ∀ (k mu : ℝ) (e T : ℝ → ℝ),
    0 ≤ k → k < 1 →
    ContinuousOn e (Set.Icc 0 1) →
    (∀ x ∈ Set.Icc 0 1, HasDerivAt T (-k * x * (e x - T x) / (1 - k * x ^ 2)) x) →
    T 1 = mu →
    (∀ x ∈ Set.Icc 0 1, T x ≤ e x) →
    (∀ x ∈ Set.Icc 0 1, R.readout () () mu ≤ T x ∧ mu ≤ e x) ∧
    0 ≤ energyExcess k mu e ∧
    0 ≤ inertiaExcess k mu e ∧
    energyExcess k mu e - 2 * k * inertiaExcess k mu e =
      (∫ x in (0 : ℝ)..1, weight k x * (e x - T x)) ∧
    (energyExcess k mu e = 2 * k * inertiaExcess k mu e ↔
      ∀ x ∈ Set.Icc 0 1, e x = mu ∧ T x = mu)

private abbrev arena : Arena := ⟨signature, stringLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hT : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (-(1 / 4 : ℝ) * x * ((1 : ℝ) - 1) / (1 - (1 / 4 : ℝ) * x ^ 2)) x := by
    intro x _
    simpa using (hasDerivAt_const x (1 : ℝ))
  have minimum := (law (1 / 4) 1 (fun _ => 1) (fun _ => 1)
    (by norm_num) (by norm_num) continuous_const.continuousOn hT rfl
    (fun _ _ => le_rfl)).1 1 (by norm_num [Set.mem_Icc])
  have impossible := minimum.1
  change (2 : ℝ) ≤ 1 at impossible
  norm_num at impossible

def source : Registration arena (type_of% excess_identity_and_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨excess_identity_and_minimum, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    excess_identity_and_minimum (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.RotatingStringEnergy.excess_identity_and_minimum.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.RotatingStringEnergy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ mu => mu) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.RotatingStringEnergy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.RotatingStringEnergy
