import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.QPECircularTailThreshold
import Reg.Support.SingleDependentReadout

/-! A source-bound readout of the inclusive window as its radius varies. -/

namespace Reg.D5.S3.Quantum.QPECircularTailThreshold
open QuantumPhaseEstimationGeneral
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ε => circularTail p.1 p.2 ε) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (θ ε : ℝ),
    R.readout () ⟨n, θ⟩ ε = 1 ↔ (2 : ℝ) ^ n * ε ≤ foldedOffset (2 ^ n) θ

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 0 0 0).2 (by simp [foldedOffset])
  change (0 : ℝ) = 1 at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  change circularTail 0 0 0 ≠ circularTail 0 0 1
  have h₀ := (circularTail_eq_one_iff 0 0 0).2 (by simp [foldedOffset])
  have h₁ : circularTail 0 0 1 ≠ 1 := by
    rw [ne_eq, circularTail_eq_one_iff]
    simp [foldedOffset]
  rw [h₀]
  exact h₁.symm

def source_registration : Registration arena (type_of% @circularTail_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circularTail_eq_one_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@circularTail_eq_one_iff) (Realization signature) Type Unit := {
  unitName := `QuantumPhaseEstimationGeneral.circularTail_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QPECircularTailThreshold.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p ε => circularTail p.1 p.2 ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Quantum.QPECircularTailThreshold
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.QPECircularTailThreshold
