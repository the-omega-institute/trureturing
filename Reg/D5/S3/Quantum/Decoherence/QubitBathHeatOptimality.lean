import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.QubitBathHeatOptimality
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the signed bath marginal. -/

namespace Reg.D5.S3.Quantum.Decoherence.QubitBathHeatOptimality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft partialTraceRight)
open _root_.ExactQubitBathErasure (Qubit TwoQubits IsRankTwoProjection thermalSpectrumState biasedQubit)
open _root_.QubitBathHeatOptimality (signed_bias_witness)

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubits)
    (fun _ => Matrix Qubit Qubit ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ ρ => partialTraceLeft ρ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s y : ℝ}, 0 ≤ r → |s| + |y| ≤ r →
    ∃ P, IsRankTwoProjection P ∧
      partialTraceRight (thermalSpectrumState r P) = biasedQubit s ∧
      R.readout () () (thermalSpectrumState r P) = biasedQubit y

private theorem biased_one_ne_zero : biasedQubit 1 ≠ 0 := by
  intro h
  have he := congrArg (fun M : Matrix Qubit Qubit ℂ => M 0 0) h
  norm_num [biasedQubit, Matrix.diagonal_apply_eq] at he

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, he⟩ := h (r := 1) (s := 0) (y := 1) (by norm_num) (by norm_num)
  exact biased_one_ne_zero he.symm

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨P, _, _, hB⟩ := signed_bias_witness (r := 1) (s := 0) (y := 1)
    (by norm_num) (by norm_num)
  refine ⟨(), thermalSpectrumState 1 P, 0, ?_⟩
  change partialTraceLeft (thermalSpectrumState 1 P) ≠ partialTraceLeft (0 : TwoQubits)
  rw [hB, show partialTraceLeft (0 : TwoQubits) = 0 by ext; simp [partialTraceLeft]]
  exact biased_one_ne_zero

def source_registration : Registration arena (type_of% @signed_bias_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_bias_witness, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_bias_witness) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathHeatOptimality.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathHeatOptimality.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => partialTraceLeft ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathHeatOptimality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Quantum.Decoherence.QubitBathHeatOptimality
