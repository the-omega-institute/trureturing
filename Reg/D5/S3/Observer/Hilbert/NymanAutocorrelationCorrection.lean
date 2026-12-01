import Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
import D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
open _root_.D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection
open Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
open LeanInformationAudit Real Set

private def correctionArena : Arena where
  signature := signature
  Law R := ∀ q : ℕ, 1 ≤ q →
    let C := (1 - eulerMascheroniConstant + log (2 * π) + log q) / 2
    π^2 / (72 * (q : ℝ)) - ((q : ℝ) * R.readout () () (q : ℝ)⁻¹ - C) ∈
      Icc 0 (1 / (24 * (q : ℝ)^3))

private theorem correctionRejected : ¬ correctionArena.Law rejected := by
  intro h
  have hbad := (Set.mem_Icc.mp (h 1 le_rfl)).2
  have hreadout : rejected.readout () () (((1 : ℕ) : ℝ)⁻¹) = -1 := rfl
  rw [hreadout] at hbad
  norm_num [log_one] at hbad
  have hp := log_nonneg (show 1 ≤ 2 * π by linarith only [pi_gt_three])
  nlinarith only [hbad, eulerMascheroniConstant_lt_two_thirds, hp, sq_nonneg π]

def correctionFamily : Registration correctionArena (type_of% @autocorrelation_integer_correction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@autocorrelation_integer_correction, rejected, correctionRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    correctionArena.Law actual rejected correctionRejected
  dependence := dependence

def correctionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@autocorrelation_integer_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection.autocorrelation_integer_correction.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection.correctionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨correctionArena⟩
  objectArena := .source ⟨correctionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source correctionArena ⟨correctionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => autocorrelation x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationCorrection
