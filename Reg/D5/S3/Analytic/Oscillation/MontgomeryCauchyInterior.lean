import D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open LeanInformationAudit MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Oscillation.OrdinateCounting
open _root_.D5.S3.Analytic.Oscillation.GaussianSpectrum (LocalCount)
open _root_.D5.S3.Analytic.Oscillation.MontgomeryWindow (montgomery)
open _root_.D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
open _root_.D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
open _root_.D5.S3.Weil.ZeroData.ZetaSpectrumLocalCount (zetaSpectrum_localCount)
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData)
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

namespace Reg.D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.log x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, Real.exp 1, ?_⟩
  change Real.log 1 ≠ Real.log (Real.exp 1)
  simp

namespace SignedEnergy

private def arena : Arena where
  signature := signature
  Law R := ∀ (S : Spectrum) (_ : CountAsymptotic S) (_ : LocalCount S),
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ a b : S.index → ℂ,
      (∀ j, ‖a j‖ ≤ (S.mult j : ℝ)) → (∀ j, ‖b j‖ ≤ (S.mult j : ℝ)) →
      let f (j : S.index) (t : ℝ) :=
        a j * (cauchyPDFReal (S.gamma j) 1 t : ℂ) +
        b j * (cauchyPDFReal (-S.gamma j) 1 t : ℂ)
      let P (t : ℝ) := ∑ j ∈ S.cut T, a j * (cauchyPDFReal (S.gamma j) 1 t : ℂ)
      let Q (t : ℝ) := ∑' j, f j t
      (∀ t, Summable (fun j => ‖f j t‖)) ∧
      (∀ U : ℝ, TendstoUniformlyOn
        (fun s : Finset S.index => fun t => ∑ j ∈ s, f j t) Q atTop (Icc (-U) U)) ∧
      |(∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2) - (∫ t in (0 : ℝ)..T, ‖P t‖ ^ 2)| ≤
        C * R.readout () () (T + 3) ^ 3

private theorem bridge : (type_of% signed_cauchy_cutoff_energy) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let S := zetaSpectrum riemannHypothesis
  obtain ⟨C, hC, h⟩ := h S (zetaSpectrum_countAsymptotic riemannHypothesis)
    (zetaSpectrum_localCount riemannHypothesis)
  have hzero (j : S.index) : ‖(0 : ℂ)‖ ≤ (S.mult j : ℝ) := by simp
  have hbound := (h 2 le_rfl (fun _ => 0) (fun _ => 0) hzero hzero).2.2
  simp [rejected, realize] at hbound
  linarith

def family : Registration arena (type_of% signed_cauchy_cutoff_energy) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp signed_cauchy_cutoff_energy, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    signed_cauchy_cutoff_energy (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior.signed_cauchy_cutoff_energy.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior.SignedEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignedEnergy

namespace ActualEnergy

private def arena : Arena where
  signature := signature
  Law R :=
    let S := zetaSpectrum riemannHypothesis
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, ∀ x ≥ (1 : ℝ),
      let Q (t : ℝ) := ∑' n : ℕ,
        let ρ := zetaZeroData.zero n
        let δ := ρ.re - 1 / 2
        (zetaZeroData.multiplicity n : ℂ) *
          (2 * (x : ℂ) ^ ((δ : ℂ) + ρ.im * Complex.I) /
            (1 + ((t - ρ.im : ℝ) + (δ : ℂ) * Complex.I) ^ 2))
      |T * Real.log T / (2 * Real.pi) *
          montgomery S (Real.log x / Real.log T) T -
        (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..T, ‖Q t‖ ^ 2)| ≤
          C * R.readout () () (T + 3) ^ 3

private theorem bridge : (type_of% actual_montgomery_full_zero_energy) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨C, hC, h⟩ := h
  have hbound := h 2 le_rfl 1 le_rfl
  apply (not_lt_of_ge ((abs_nonneg _).trans hbound))
  norm_num [rejected, realize]
  linarith

def family : Registration arena (type_of% actual_montgomery_full_zero_energy) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp actual_montgomery_full_zero_energy, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    actual_montgomery_full_zero_energy (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior.actual_montgomery_full_zero_energy.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior.ActualEnergy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActualEnergy

end Reg.D5.S3.Analytic.Oscillation.MontgomeryCauchyInterior
