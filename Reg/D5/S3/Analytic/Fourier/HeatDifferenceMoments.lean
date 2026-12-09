import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.HeatDifferenceMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Reg.Support.SingleDependentReadout

/-! The first limiting moment as an observation of the fixed L² profile. -/

open _root_.D5.S3.Analytic.Fourier.HeatDifferenceMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open Filter LeanInformationAudit MeasureTheory
open scoped ENNReal NNReal Topology

namespace Reg.D5.S3.Analytic.Fourier.HeatDifferenceMoments

noncomputable section

abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : Measure ℝ, ℝ → ℝ≥0)
    (fun p => Lp ℂ 2 p.1) (fun _ => ℝ≥0∞)

def actual : Realization signature :=
  realize signature
    (fun _ p f => weightedMoment p.1 (fun x => (p.2 x : ℝ≥0∞)) f)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∞) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (μ : Measure ℝ) (a b : ℝ → ℝ≥0) (_ha : AEMeasurable a μ) (_hb : AEMeasurable b μ)
    (f g : Lp ℂ 2 μ) (gs : ℕ → Lp ℂ 2 μ) (_hg : Tendsto gs atTop (𝓝 g))
    (γ : ℕ → ℝ) (_hγpos : ∀ n, 0 < γ n) (_hγ : Tendsto γ atTop (𝓝 0)),
    R.readout () ⟨μ, a⟩ f + weightedMoment μ (fun x => (b x : ℝ≥0∞)) g ≤
      liminf (fun n => weightedMoment μ (fun x => heatWeight (γ n) (a x)) f +
        weightedMoment μ (fun x => heatWeight (γ n) (b x)) (gs n)) atTop

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (Measure.dirac 0) (fun _ => 0) (fun _ => 0)
    aemeasurable_const aemeasurable_const 0 0 (fun _ => 0) tendsto_const_nhds
    (fun n => 1 / ((n : ℝ) + 1)) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  simp [rejected, realize, weightedMoment, heatWeight] at hbad

private theorem constant_moment (c : ℂ) :
    weightedMoment (Measure.dirac 0) (fun _ => 1) (Lp.const 2 (Measure.dirac 0) c) =
      ‖c‖ₑ ^ 2 := by
  unfold weightedMoment
  calc
    _ = ∫⁻ _ : ℝ, ‖c‖ₑ ^ 2 ∂Measure.dirac 0 := by
      apply lintegral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 2) (μ := Measure.dirac (0 : ℝ)) (c := c)]
        with x hx
      simp only [hx, Function.const_apply, one_mul]
    _ = _ := lintegral_dirac 0 _

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Measure.dirac 0, fun _ => 1⟩,
    Lp.const 2 (Measure.dirac 0) 0, Lp.const 2 (Measure.dirac 0) 1, ?_⟩
  change weightedMoment _ (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) (Lp.const 2 _ 0) ≠
    weightedMoment _ (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) (Lp.const 2 _ 1)
  simp only [ENNReal.coe_one, constant_moment, enorm_zero, enorm_one]
  simp

def evidence : Registration arena (type_of% weightedMoment_add_le_liminf) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weightedMoment_add_le_liminf, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    weightedMoment_add_le_liminf (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.HeatDifferenceMoments.weightedMoment_add_le_liminf.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.HeatDifferenceMoments.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p f => weightedMoment p.1 (fun x => (p.2 x : ℝ≥0∞)) f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.HeatDifferenceMoments
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.HeatDifferenceMoments
