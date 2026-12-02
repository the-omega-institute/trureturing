import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound

/-! Source-bound audit of the real witness expectation. -/

namespace Reg.D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM
  (BipartiteOp SchmidtNumberLE)
open _root_.D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound
  (schmidtNumberLE_partialTranspose_witness_bound)
open _root_.D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open _root_.Matrix
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false
noncomputable section

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d r : ℕ} (ρ W : BipartiteOp d), SchmidtNumberLE ρ r →
    ∀ {a b : ℝ}, a ≤ b →
    (a : ℂ) • (1 : BipartiteOp d) ≤ partialTranspose W →
    partialTranspose W ≤ (b : ℂ) • (1 : BipartiteOp d) →
    R.readout () () (ρ * W).trace ≤ b + (b - a) * ((r : ℝ) - 1) / 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let u : Ket (Fin 1 × Fin 1) := ⟨fun _ => 1, by simp⟩
  let ρ := _root_.D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM.proj u
  have hρ : SchmidtNumberLE ρ 1 := by
    refine ⟨1, fun _ => 1, fun _ => u, by simp, by simp, ?_, by simp [ρ]⟩
    intro k
    exact le_trans (Matrix.rank_le_card_width _) (by simp)
  have hpt : partialTranspose (0 : BipartiteOp 1) = 0 := rfl
  have he := h ρ 0 hρ (a := 0) (b := 0) le_rfl (by simp [hpt]) (by simp [hpt])
  change (1 : ℝ) ≤ 0 + (0 - 0) * (((1 : ℕ) : ℝ) - 1) / 2 at he
  exact (not_le_of_gt zero_lt_one)
    (by simpa only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero] using he)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  cases i
  norm_num [actual, realize]

def sourceRegistration : Registration arena
    (type_of% @schmidtNumberLE_partialTranspose_witness_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schmidtNumberLE_partialTranspose_witness_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schmidtNumberLE_partialTranspose_witness_bound) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.SchmidtNumber.PartialTransposeWitnessBound
