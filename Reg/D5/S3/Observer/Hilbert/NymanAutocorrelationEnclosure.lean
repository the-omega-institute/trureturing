import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
import Mathlib.Analysis.Real.Pi.Bounds

/-! Source-bound readout of the autocorrelation in its reciprocal-integer enclosure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
open _root_.D5.S3.Observer.Hilbert.NymanPowerSymbol
open LeanInformationAudit Real Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => autocorrelation x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ q : ℕ, 1 ≤ q →
    let C := (1 - eulerMascheroniConstant + log (2 * π) + log q) / 2
    (q : ℝ) * R.readout () () (q : ℝ)⁻¹ - C ∈ Icc 0 (5 / (24 * (q : ℝ)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (Set.mem_Icc.mp (h 1 le_rfl)).1
  have hreadout : rejected.readout () () (((1 : ℕ) : ℝ)⁻¹) = -1 := rfl
  rw [hreadout] at hbad
  norm_num [log_one] at hbad
  have hp := log_nonneg (show 1 ≤ 2 * π by linarith only [pi_gt_three])
  linarith only [hbad, eulerMascheroniConstant_lt_two_thirds, hp]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, (256 : ℝ)⁻¹, ?_⟩
  change autocorrelation 1 ≠ autocorrelation (256 : ℝ)⁻¹
  have hsmall := (Set.mem_Icc.mp (autocorrelation_integer_enclosure 1 le_rfl)).1
  norm_num [log_one] at hsmall
  have hp0 := log_nonneg (show 1 ≤ 2 * π by linarith only [pi_gt_three])
  have hfirst : (1 / 6 : ℝ) < autocorrelation 1 := by
    linarith only [hsmall, eulerMascheroniConstant_lt_two_thirds, hp0]
  have hlarge := (Set.mem_Icc.mp (autocorrelation_integer_enclosure 256 (by decide))).2
  norm_num at hlarge
  have hp1 : log (2 * π) ≤ 7 := by
    have hh := log_le_sub_one_of_pos (show 0 < 2 * π by positivity)
    linarith only [hh, pi_lt_four]
  have hlog : log 256 ≤ 8 := by
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, log_pow]
    norm_num at h2 ⊢
    linarith only [h2]
  have hlast : autocorrelation (256 : ℝ)⁻¹ < (1 / 6 : ℝ) := by
    linarith only [hlarge, one_half_lt_eulerMascheroniConstant, hp1, hlog]
  exact ne_of_gt (hlast.trans hfirst)

def family : Registration arena (type_of% @autocorrelation_integer_enclosure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@autocorrelation_integer_enclosure, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@autocorrelation_integer_enclosure) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure.autocorrelation_integer_enclosure.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => autocorrelation x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
  unitName := `D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure.autocorrelation_integer_correction.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure.correctionFamily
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
    owner := `D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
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

end Reg.D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
