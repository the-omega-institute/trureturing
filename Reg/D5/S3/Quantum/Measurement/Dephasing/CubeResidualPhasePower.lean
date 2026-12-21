import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower

open _root_.D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

/-- Minimum residual power as the common nonedge rate varies. -/
def actual : Realization signature :=
  realize signature (fun _ p r => 5 * max 0 (p.1 + p.2.1 + p.2.2 - 4 * r) / 4)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c r k : ℝ)
    (_ha : a ≤ b + c) (_hb : b ≤ a + c) (_hc : c ≤ a + b)
    (_hu : b + c ≤ a + 2 * r) (_hv : a + c ≤ b + 2 * r) (_hw : a + b ≤ c + 2 * r)
    (_hr : 2 * r ≤ a + b + c),
    (∃ u v w t : ℝ,
      (∃ p q i j x y : ℝ,
        (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ x ∧ 0 ≤ y) ∧
        r - t = p + q + i + j + x + y ∧
        a - u = r - t - p + q ∧ b - v = r - t - i + j ∧ c - w = r - t - x + y) ∧
      (u ≤ v + w ∧ v ≤ u + w ∧ w ≤ u + v ∧
        v + w ≤ u + 2 * t ∧ u + w ≤ v + 2 * t ∧ u + v ≤ w + 2 * t ∧
        2 * t ≤ u + v + w) ∧
      (u + v + w + 4 * t) / 4 ≤ k) ↔
    R.readout () ⟨a, b, c⟩ r ≤ k

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu : (1 : ℝ) ≤ 0 := hzero.mp
    ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0, by norm_num⟩, by norm_num, by norm_num⟩
  norm_num at hu

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1⟩, 1 / 2, 3 / 4, ?_⟩
  norm_num [actual, realize, max_def]

def family : Registration arena (type_of% @residual_budget_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨residual_budget_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@residual_budget_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower.residual_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p r => 5 * max 0 (p.1 + p.2.1 + p.2.2 - 4 * r) / 4)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
                "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Measurement.Dephasing.CubeResidualPhasePower
