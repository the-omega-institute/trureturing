import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the bath radius at prescribed heat. -/

namespace Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open _root_.ExactQubitBathErasure (TwoQubits biasedQubit supportedInput bathHeat)
open _root_.QubitBathPartialTransposeSpectrum (bathBlochRadius bathBlochRadius_heat_iff)
open LeanInformationAudit Matrix Unitary

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubits) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ ρ => bathBlochRadius ρ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s Δ Q b : ℝ}, 0 ≤ s → s ≤ r → 0 < Δ →
    ((∃ ρ : TwoQubits, (∃ U : unitary TwoQubits, conjStarAlgAut ℂ _ U (supportedInput r) = ρ) ∧
      partialTraceRight ρ = biasedQubit s ∧ bathHeat Δ r ρ = Q ∧ R.readout () () ρ = b) ↔
      b ∈ Set.Icc |r - 2 * Q / Δ| (r - s))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hends : (1 / 2 : ℝ) ∈ Set.Icc |1 - 2 * (1 / 2) / 1| (1 - 1 / 2) := by norm_num
  obtain ⟨ρ, _, _, _, heq⟩ :=
    (h (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).2 hends
  change (0 : ℝ) = 1 / 2 at heq
  norm_num at heq

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  have attain {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1 / 2) :
      ∃ ρ, bathBlochRadius ρ = b := by
    have hb : b ∈ Set.Icc |1 - 2 * (1 / 2) / 1| (1 - 1 / 2) := by
      refine ⟨?_, ?_⟩ <;> norm_num <;> assumption
    obtain ⟨ρ, _, _, _, heq⟩ :=
      (bathBlochRadius_heat_iff (r := 1) (s := 1 / 2) (Δ := 1) (Q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)).2 hb
    exact ⟨ρ, heq⟩
  obtain ⟨ρ₀, h₀⟩ := attain (b := 0) (by norm_num) (by norm_num)
  obtain ⟨ρ₁, h₁⟩ := attain (b := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(), ρ₀, ρ₁, ?_⟩
  change bathBlochRadius ρ₀ ≠ bathBlochRadius ρ₁
  rw [h₀, h₁]
  norm_num

def source_registration : Registration arena (type_of% @bathBlochRadius_heat_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bathBlochRadius_heat_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bathBlochRadius_heat_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ρ => bathBlochRadius ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Decoherence.QubitBathPartialTransposeSpectrum
