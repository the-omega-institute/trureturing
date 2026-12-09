import D5.S3.Quantum.Information.GramGeometry.QutritByNPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.QutritByNPurity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.QutritByNPurity
  (State FlatNormalized purityDeficit sharp_normalized_purity)
open _root_.Reg.Support

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature ℕ State (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ρ => (ρ * ρ).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (n : ℕ), 0 < n →
    let readout := fun ρ : State n => model.readout () n ρ
    (∀ ρ : State n, ρ.PosSemidef → FlatNormalized ρ →
      ρ.trace = 1 ∧
      readout ρ ≤ (9 * (n : ℝ) - purityDeficit n) / (3 * (n : ℝ))^2) ∧
    ∃ ρ : State n, ρ.PosSemidef ∧ ρ.trace = 1 ∧ FlatNormalized ρ ∧
      readout ρ = (9 * (n : ℝ) - purityDeficit n) / (3 * (n : ℝ))^2

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, hp⟩ := (h 3 (by decide)).2
  norm_num [rejected, realize, purityDeficit] at hp

private def uniform : State 3 := (1/9 : ℝ) • 1

private theorem uniform_purity : (uniform * uniform).trace = 1/9 := by
  norm_num [uniform, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_prod]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨ρ, _, _, _, hp⟩ := (sharp_normalized_purity 3 (by decide)).2
  have hEnd : (ρ*ρ).trace = 7/27 := by norm_num [purityDeficit] at hp ⊢; exact hp
  refine ⟨3, uniform, ρ, ?_⟩
  change (uniform * uniform).trace ≠ (ρ*ρ).trace
  rw [uniform_purity, hEnd]
  norm_num

def source : Registration arena (type_of% @sharp_normalized_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_normalized_purity, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_normalized_purity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.QutritByNPurity.sharp_normalized_purity.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.QutritByNPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => (ρ*ρ).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.QutritByNPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.QutritByNPurity
