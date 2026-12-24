import D5.S3.Analytic.Fourier.CenteredEvenMoment
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Reg.Support.UniverseSingleReadout

/-! Registration of the extended even moment as the limit readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Reg.D5.S3.Analytic.Fourier.CenteredEvenMoment

open _root_.D5.S3.Analytic.Fourier.CenteredEvenMoment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ (fun _ => Measure ℝ) (fun _ => ℝ≥0∞)

private def actual : Realization signature :=
  realize signature (fun _ n μ => ∫⁻ x, ENNReal.ofReal (x ^ (2 * n)) ∂μ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => ∞) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (μ : Measure ℝ) (n : ℕ),
    Tendsto (fun h : ℝ => ∫⁻ x, ENNReal.ofReal
      ((2 - 2 * Real.cos (h * x)) ^ n / h ^ (2 * n)) ∂μ) (𝓝[≠] 0)
      (𝓝 (R.readout () n μ))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (0 : Measure ℝ) 1
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[≠] 0) (𝓝 ∞) := by
    simp [erased, realize] at h
  exact ENNReal.zero_ne_top (tendsto_nhds_unique tendsto_const_nhds hz)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, Measure.dirac 1, ?_⟩
  change (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * 1)) ∂(0 : Measure ℝ)) ≠
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * 1)) ∂Measure.dirac 1
  rw [lintegral_zero_measure, lintegral_dirac]
  norm_num

def source : Registration arena (type_of% @tendsto_centered_even_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_centered_even_moment, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_centered_even_moment) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CenteredEvenMoment.tendsto_centered_even_moment.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CenteredEvenMoment.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Fourier.CenteredEvenMoment
