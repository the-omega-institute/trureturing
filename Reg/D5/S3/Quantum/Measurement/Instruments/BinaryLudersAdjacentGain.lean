import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain

open LeanInformationAudit Finset Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain (two_value_gain)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev gainSignature : Signature.{0, 0, 0, 0, 0} :=
  signature ℕ (fun n => Fin (n + 1) → ℝ) (fun _ => ℝ)

private def gainActual : Realization gainSignature :=
  realize gainSignature (fun _ _ nodes => inverseGain nodes) (fun e => nomatch e)

private def gainVanished : Realization gainSignature :=
  realize gainSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev gainArena : Arena where
  signature := gainSignature
  Law R := ∀ {n : ℕ} (nodes : Fin (n + 1) → ℝ) (hn : 0 < n), StrictMono nodes →
    (∀ i, nodes i ∈ Set.Icc (0 : ℝ) 1) →
    R.readout () n nodes =
      (1 / 2 : ℝ) * univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun k : Fin n =>
        (∑ j, |(countMatrix n nodes)⁻¹ j k.castSucc|) + ∑ j, |(countMatrix n nodes)⁻¹ j k.succ|)

private theorem gainVanished_fails : ¬gainArena.Law gainVanished := by
  intro h
  have hmono : StrictMono (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hunit (i : Fin 2) : (![0, 1] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num
  have hbad := h (n := 1) ![0, 1] (by decide) hmono hunit
  have he := inverse_gain_eq_adjacent_max (n := 1) ![0, 1] (by decide) hmono hunit
  change (0 : ℝ) = _ at hbad
  rw [← hbad, two_value_gain (by norm_num : (0 : ℝ) < 1)] at he
  norm_num at he

private theorem gainDependence : ObservationalDependence gainSignature gainActual := by
  intro _
  refine ⟨1, ![0, 1], ![0, 1 / 2], ?_⟩
  change inverseGain ![0, 1] ≠ inverseGain ![0, 1 / 2]
  rw [two_value_gain (by norm_num : (0 : ℝ) < 1),
    two_value_gain (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

def gainEvidence : Registration gainArena (type_of% (@inverse_gain_eq_adjacent_max)) where
  actual := gainActual
  bridge := Iff.rfl
  variation := ⟨@inverse_gain_eq_adjacent_max, gainVanished, gainVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gainArena.Law gainActual gainVanished gainVanished_fails
  dependence := gainDependence

def adjacentGainRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@inverse_gain_eq_adjacent_max) (Realization gainSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain.inverse_gain_eq_adjacent_max.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain.gainEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gainArena⟩
  objectArena := .source ⟨gainArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source gainArena ⟨gainEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSignature (fun _ _ nodes => inverseGain nodes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersAdjacentGain
