import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates

open _root_.D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

/-- Upper endpoint of the total power as the third directional rate varies. -/
def actual : Realization signature :=
  realize signature (fun _ p c => (p.1 + p.2 + c) / 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c r : ℝ),
    (∃ p q u v x y : ℝ,
      (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y) ∧
      r = p + q + u + v + x + y ∧
      a = r - p + q ∧ b = r - u + v ∧ c = r - x + y) ↔
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
      max ((a + b + c) / 4) ((a + b + c) / 2 - min a (min b c)) ≤ r ∧
      r ≤ R.readout () ⟨a, b⟩ c

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs := (h 0 0 0 0).mp ⟨0, 0, 0, 0, 0, 0, by norm_num⟩
  have hu : (0 : ℝ) ≤ -1 := hs.2.2.2.2
  norm_num at hu

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, 1, 2, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @edge_power_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨edge_power_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@edge_power_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates.edge_power_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => (p.1 + p.2 + c) / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Measurement.Dephasing.CubeEdgePhaseRates
