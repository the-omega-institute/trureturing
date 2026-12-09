import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.SignedCosineCovariance
import Reg.Support.SingleDependentReadout

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open _root_.D5.S3.Analytic.Fourier.ExponentialWindowComparison (WindowL2)
open _root_.D5.S3.Analytic.Fourier.SignedCosineCovariance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.SignedCosineCovariance

abbrev WindowOperator := WindowL2 →L[ℂ] WindowL2

abbrev gainSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    Unit (fun _ => WindowOperator) (fun _ => ℝ)

def gainActual : Realization gainSignature :=
  realize gainSignature (fun _ _ C => ‖C‖) (fun e => nomatch e)

def gainZero : Realization gainSignature :=
  realize gainSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev gainArena : Arena where
  signature := gainSignature
  Law R := ∀ {A : ℝ} (Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
    MemLp (fun r : ℝ => r) 2 μ →
    |R.readout () () (signedCovariance A Z μ) -
      (1 + |Real.sinc (2 * A * Z + A * (∫ r, r ∂μ))|) / 2| ≤
      ((1 / 3 + 1 / Real.sqrt 5) / 8) * A ^ 2 * Var[(fun r : ℝ => r); μ]

private theorem point_mass_gain (Z : ℝ) :
    ‖signedCovariance 1 Z (Measure.dirac (0 : ℝ))‖ = (1 + |Real.sinc (2 * Z)|) / 2 := by
  have h := abs_norm_signedCovariance_sub_sinc_le (A := 1)
    Z (Measure.dirac 0) (memLp_dirac (by simp))
  have hz : |‖signedCovariance 1 Z (Measure.dirac (0 : ℝ))‖ -
      (1 + |Real.sinc (2 * Z)|) / 2| ≤ 0 := by
    simpa [variance_dirac, integral_dirac] using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

example (Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun r : ℝ => r) 2 μ) :
    ‖signedCovariance 0 Z μ‖ = 1 := by
  have h := abs_norm_signedCovariance_sub_sinc_le (A := 0) Z μ hμ
  have hz : |‖signedCovariance 0 Z μ‖ - 1| ≤ 0 := by
    simpa using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

private theorem gain_rejected : ¬ gainArena.Law gainZero := by
  intro h
  have h₀ := @h 1 0 (Measure.dirac 0) inferInstance (memLp_dirac (by simp))
  norm_num [gainZero, realize, variance_dirac, integral_dirac] at h₀

private theorem gain_dependence : ObservationalDependence gainSignature gainActual := by
  intro i
  refine ⟨(), signedCovariance 1 0 (Measure.dirac (0 : ℝ)), 0, ?_⟩
  change ‖signedCovariance 1 0 (Measure.dirac (0 : ℝ))‖ ≠ ‖(0 : WindowOperator)‖
  rw [point_mass_gain]
  norm_num

def gainFamily : Registration gainArena (type_of% @abs_norm_signedCovariance_sub_sinc_le) where
  actual := gainActual
  bridge := Iff.rfl
  variation := ⟨abs_norm_signedCovariance_sub_sinc_le, gainZero, gain_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gainArena.Law gainActual gainZero gain_rejected
  dependence := gain_dependence

def gainAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@abs_norm_signedCovariance_sub_sinc_le) (Realization gainSignature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.SignedCosineCovariance.gainUnit
  realizationName := `Reg.D5.S3.Analytic.Fourier.SignedCosineCovariance.gainFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gainArena⟩
  objectArena := .source ⟨gainArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gainArena ⟨gainFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSignature
    (fun _ _ C => ‖C‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.SignedCosineCovariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.SignedCosineCovariance
