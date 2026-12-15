import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the first informative count length. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain (two_value_gain)
open _root_.Reg.Support.SingleDependentReadout (signature)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev countSignature : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun p => Fin p.1 → ℝ)
    (fun p => (Fin p.1 → ℝ) → Fin (p.2 + 1) → ℝ)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ p nodes => countLaw p.2 nodes) (fun e => nomatch e)

private def countVanished : Realization countSignature :=
  realize countSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ {r N : ℕ} (nodes : Fin r → ℝ), StrictMono nodes →
    let law := R.readout () ⟨r, N⟩ nodes
    ((∀ p q, IsPopulation p → IsPopulation q → law p = law q → p = q) ↔ r ≤ N + 1) ∧
    (N + 1 < r → ∃ p q, IsPopulation p ∧ IsPopulation q ∧
      totalVariation p q = 1 ∧ law p = law q)

private theorem zero_one_order : StrictMono (![0, 1] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem countVanished_fails : ¬countArena.Law countVanished := by
  intro h
  have horig := (h (![0, 1] : Fin 2 → ℝ) zero_one_order (N := 1)).1.mpr (by decide)
  have p_pos : IsPopulation (![1, 0] : Fin 2 → ℝ) := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have q_pos : IsPopulation (![0, 1] : Fin 2 → ℝ) := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have he := horig _ _ p_pos q_pos rfl
  have h0 := congrFun he (0 : Fin 2)
  norm_num at h0

private theorem countDependence : ObservationalDependence countSignature countActual := by
  intro _
  refine ⟨⟨1, 1⟩, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have h1 := congrFun (congrFun h (fun _ => 1)) 1
  norm_num [countActual, realize, countLaw, countMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one] at h1

def countEvidence : Registration countArena (type_of% (@informative_length)) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@informative_length, countVanished, countVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    countArena.Law countActual countVanished countVanished_fails
  dependence := countDependence

def countRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@informative_length) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery.informative_length.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery.countEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source countArena ⟨countEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p nodes => countLaw p.2 nodes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev gainSignature : Signature :=
  signature ℕ (fun n => Fin (n + 2) → ℝ) (fun _ => ℝ)

private def gainActual : Realization gainSignature :=
  realize gainSignature (fun _ _ nodes => inverseGain nodes) (fun e => nomatch e)

private def gainVanished : Realization gainSignature :=
  realize gainSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev gainArena : Arena where
  signature := gainSignature
  Law R := ∀ {n : ℕ} (nodes : Fin (n + 2) → ℝ), StrictMono nodes →
    let A := R.readout () n nodes
    IsLeast {C : ℝ | ∀ p q, IsPopulation p → IsPopulation q →
      totalVariation p q ≤ C * totalVariation (countLaw (n + 1) nodes p)
        (countLaw (n + 1) nodes q)} A ∧
    (∃ p q, IsPopulation p ∧ IsPopulation q ∧ totalVariation p q = 1 ∧
      totalVariation (countLaw (n + 1) nodes p) (countLaw (n + 1) nodes q) = 1 / A) ∧
    (∀ s : ℝ, 0 ≤ s → IsGreatest {d : ℝ | ∃ p q, IsPopulation p ∧ IsPopulation q ∧
      totalVariation (countLaw (n + 1) nodes p) (countLaw (n + 1) nodes q) ≤ s ∧
      d = totalVariation p q} (min 1 (A * s)))

private theorem gainVanished_fails : ¬gainArena.Law gainVanished := by
  intro h
  have hl := h (n := 0) (![0, 1] : Fin 2 → ℝ) zero_one_order
  obtain ⟨p, q, hp, hq, htv, _⟩ := hl.2.1
  have htest := hl.1.1 p q hp hq
  change totalVariation p q ≤ 0 * _ at htest
  rw [htv, zero_mul] at htest
  norm_num at htest

private theorem gainDependence : ObservationalDependence gainSignature gainActual := by
  intro _
  refine ⟨0, ![0, 1], ![0, 1/2], ?_⟩
  change inverseGain ![0, 1] ≠ inverseGain ![0, 1/2]
  rw [two_value_gain (by norm_num : (0:ℝ) < 1),
    two_value_gain (by norm_num : (0:ℝ) < 1/2)]
  norm_num

def gainEvidence : Registration gainArena (type_of% (@inverse_gain_and_modulus)) where
  actual := gainActual
  bridge := Iff.rfl
  variation := ⟨@inverse_gain_and_modulus, gainVanished, gainVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gainArena.Law gainActual gainVanished gainVanished_fails
  dependence := gainDependence

def gainRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@inverse_gain_and_modulus) (Realization gainSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery.inverse_gain_and_modulus.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery.gainEvidence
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
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
