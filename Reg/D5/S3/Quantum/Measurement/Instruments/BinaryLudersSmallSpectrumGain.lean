import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
import Reg.Support.SingleDependentReadout

/-! Source-bound gain audits for the two- and three-value formulas. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersCountRecovery
open _root_.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
open _root_.Reg.Support.SingleDependentReadout (signature)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev twoSignature : Signature :=
  signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def twoActual : Realization twoSignature :=
  realize twoSignature (fun _ a b => inverseGain ![a, b]) (fun e => nomatch e)

private def twoVanished : Realization twoSignature :=
  realize twoSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev twoArena : Arena where
  signature := twoSignature
  Law R := ∀ {a b : ℝ}, a < b → R.readout () a b = 1 / (b-a)

private theorem twoVanished_fails : ¬twoArena.Law twoVanished := by
  intro h
  have hf := h (a := 0) (b := 1) (by norm_num)
  change (0 : ℝ) = 1 / (1-0) at hf
  norm_num at hf

private theorem twoDependence : ObservationalDependence twoSignature twoActual := by
  intro _
  refine ⟨0, 1, 1/2, ?_⟩
  change inverseGain ![0, 1] ≠ inverseGain ![0, 1/2]
  rw [two_value_gain (by norm_num : (0:ℝ) < 1),
    two_value_gain (by norm_num : (0:ℝ) < 1/2)]
  norm_num

def twoEvidence : Registration twoArena (type_of% (@two_value_gain)) where
  actual := twoActual
  bridge := Iff.rfl
  variation := ⟨@two_value_gain, twoVanished, twoVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    twoArena.Law twoActual twoVanished twoVanished_fails
  dependence := twoDependence

def twoRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@two_value_gain) (Realization twoSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain.two_value_gain.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain.twoEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨twoArena⟩
  objectArena := .source ⟨twoArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source twoArena ⟨twoEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize twoSignature (fun _ a b => inverseGain ![a, b]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev threeSignature : Signature :=
  signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def threeActual : Realization threeSignature :=
  realize threeSignature (fun _ ab c => inverseGain ![ab.1, ab.2, c]) (fun e => nomatch e)

private def threeVanished : Realization threeSignature :=
  realize threeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev threeArena : Arena where
  signature := threeSignature
  Law R := ∀ {a b c : ℝ}, 0 ≤ a → a < b → b < c → c ≤ 1 →
    inverseColumnDistance ![a, b, c] 0 1 = (a+c) / (2*(b-a)*(c-b)) ∧
    inverseColumnDistance ![a, b, c] 1 2 = (2-a-c) / (2*(b-a)*(c-b)) ∧
    R.readout () ⟨a, b⟩ c = (1 + |a+c-1|) / (2*(b-a)*(c-b))

private theorem threeVanished_fails : ¬threeArena.Law threeVanished := by
  intro h
  have hf := (h (a := 0) (b := 1/2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
  change (0 : ℝ) = (1 + |0+1-1|) / (2*(1/2-0)*(1-1/2)) at hf
  norm_num at hf

private theorem threeDependence : ObservationalDependence threeSignature threeActual := by
  intro _
  refine ⟨⟨0, 1/2⟩, 1, 3/4, ?_⟩
  change inverseGain ![0, 1/2, 1] ≠ inverseGain ![0, 1/2, 3/4]
  rw [(three_value_gain (a := 0) (b := 1/2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2,
    (three_value_gain (a := 0) (b := 1/2) (c := 3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2]
  norm_num

def threeEvidence : Registration threeArena (type_of% (@three_value_gain)) where
  actual := threeActual
  bridge := Iff.rfl
  variation := ⟨@three_value_gain, threeVanished, threeVanished_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    threeArena.Law threeActual threeVanished threeVanished_fails
  dependence := threeDependence

def threeRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@three_value_gain) (Realization threeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain.three_value_gain.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain.threeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨threeArena⟩
  objectArena := .source ⟨threeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source threeArena ⟨threeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize threeSignature (fun _ ab c => inverseGain ![ab.1, ab.2, c]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Instruments.BinaryLudersSmallSpectrumGain
