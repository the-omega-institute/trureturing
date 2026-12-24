import D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The unit-band law observes the exponential scale factor. -/

set_option autoImplicit false

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery)
open _root_.D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum (zetaSpectrum)
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper
open Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => Real.exp) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -(2 / Real.log 2)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (2 : ℝ), ∀ α ∈ Icc (0 : ℝ) 1,
    montgomery (zetaSpectrum riemannHypothesis) α T ≤
      C * (1 + Real.log T * R.readout () () (-2 * α * Real.log T))

private theorem bridge : (type_of% actual_montgomery_unit_band_upper) ↔ arena.Law actual :=
  Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨C, hC, h⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ montgomery (zetaSpectrum riemannHypothesis) 0 2 := by
    unfold montgomery
    simp only [zero_mul, Real.cos_zero, mul_one]
    positivity
  have hb := h 2 le_rfl 0 ⟨le_rfl, zero_le_one⟩
  change _ ≤ C * (1 + Real.log 2 * -(2 / Real.log 2)) at hb
  have hr : 1 + Real.log 2 * -(2 / Real.log 2) = -1 := by
    field_simp
    <;> ring
  rw [hr] at hb
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

def family : Registration arena (type_of% actual_montgomery_unit_band_upper) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp actual_montgomery_unit_band_upper, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    actual_montgomery_unit_band_upper (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper.actual_montgomery_unit_band_upper.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Real.exp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryUnitBandUpper
