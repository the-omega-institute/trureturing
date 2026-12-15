import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the inverse count-matrix entry. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients

open LeanInformationAudit Finset Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
open _root_.Reg.Support.SingleDependentReadout (signature)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ n : ℕ, Σ _ : Fin (n + 1) → ℝ, Fin (n + 1)

private abbrev entrySignature : Signature :=
  signature Parameters (fun p => Fin (p.1 + 1)) (fun _ => ℝ)

private def entryActual : Realization entrySignature :=
  realize entrySignature (fun _ p k => (countMatrix p.1 p.2.1)⁻¹ p.2.2 k)
    (fun e => nomatch e)

private def entryVanished : Realization entrySignature :=
  realize entrySignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev entryArena : Arena where
  signature := entrySignature
  Law R := ∀ {n : ℕ} (nodes : Fin (n + 1) → ℝ), StrictMono nodes →
    (∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) → ∀ j k : Fin (n + 1),
    let entry := R.readout () ⟨n, nodes, j⟩ k
    let gap := ∏ i ∈ univ.erase j, (nodes j - nodes i)
    entry = (signedPolynomial nodes j).coeff k / ((n.choose k : ℝ) * gap) ∧
    |entry| = (absolutePolynomial nodes j).coeff k / ((n.choose k : ℝ) * |gap|)

private theorem entryVanished_fails : ¬entryArena.Law entryVanished := by
  intro h
  let nodes : Fin 1 → ℝ := fun _ => 0
  have mono : StrictMono nodes := by
    intro i j hij
    fin_cases i
    fin_cases j
    simp_all
  have hunit (i : Fin 1) : nodes i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [nodes]
  have hz := (h (n := 0) nodes mono hunit 0 0).1
  have he : (univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  change (0 : ℝ) = _ at hz
  norm_num [signedPolynomial, he] at hz

private theorem entryDependence : ObservationalDependence entrySignature entryActual := by
  intro _
  refine ⟨⟨1, ![0, 1], 0⟩, 0, 1, ?_⟩
  have hB : countMatrix 1 ![(0 : ℝ), 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [countMatrix, Matrix.one_apply]
  change (countMatrix 1 ![0, 1])⁻¹ 0 0 ≠ (countMatrix 1 ![0, 1])⁻¹ 0 1
  rw [hB, Matrix.inv_eq_left_inv (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = 1)]
  norm_num [Matrix.one_apply]

def entryEvidence : Registration entryArena (type_of% (@inverse_entries)) where
  actual := entryActual
  bridge := Iff.rfl
  variation := ⟨@inverse_entries, entryVanished, entryVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    entryArena.Law entryActual entryVanished entryVanished_fails
  dependence := entryDependence

def entryRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@inverse_entries) (Realization entrySignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients.inverse_entries.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients.entryEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨entryArena⟩
  objectArena := .source ⟨entryArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source entryArena ⟨entryEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize entrySignature
    (fun _ p k => (countMatrix p.1 p.2.1)⁻¹ p.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersInverseCoefficients
