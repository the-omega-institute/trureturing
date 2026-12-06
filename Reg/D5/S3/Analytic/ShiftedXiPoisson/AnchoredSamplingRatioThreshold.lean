import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The comparison law depends on the scale threshold as a function of the test ratio. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
  (comparison_sign original_cost_threshold threshold)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling
  (optimal_three_anchored_ratios threeDesignCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ => threshold) (fun e => nomatch e)

private def zeroThreshold : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ}, t ∈ Ioc 0 1 →
    ∀ {z : ℝ × ℝ}, z ∈ legalRatios →
      IsMinOn (fun z : ℝ × ℝ => threeDesignCost t z.1 z.2) legalRatios z →
      z.2 = 1 ∧ z.1 ∈ Ioo (2/3) (5/7) ∧
        ∀ r ∈ Icc (2/3 : ℝ) (5/7),
          let comparisonScale := R.readout () () r
          (r < z.1 ↔ comparisonScale < t) ∧ (r = z.1 ↔ comparisonScale = t)

private theorem zero_rejected : ¬ arena.Law zeroThreshold := by
  intro h
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨z, hz, hmin⟩ := (optimal_three_anchored_ratios ht).1
  obtain ⟨_, hbracket, hcompare⟩ := h ht hz hmin
  have htest : (5/7 : ℝ) ∈ Icc (2/3) (5/7) := by norm_num
  have hbad := (hcompare _ htest).1.mpr (show (0 : ℝ) < 1 by norm_num)
  exact (not_lt_of_ge hbracket.2.le) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨z, hz, hmin⟩ := (optimal_three_anchored_ratios ht).1
  obtain ⟨_, hbracket, hcompare⟩ := original_cost_threshold ht hz hmin
  have hl : (2/3 : ℝ) ∈ Icc (2/3) (5/7) := by norm_num
  have hu : (5/7 : ℝ) ∈ Icc (2/3) (5/7) := by norm_num
  have hl' : threshold (2/3) < 1 := (hcompare _ hl).1.mp hbracket.1
  have hu' : ¬ threshold (5/7) < 1 :=
    fun h => (not_lt_of_ge hbracket.2.le) ((hcompare _ hu).1.mpr h)
  refine ⟨(), 2/3, 5/7, ?_⟩
  intro he
  change threshold (2/3) = threshold (5/7) at he
  exact hu' (he ▸ hl')

def thresholdFamily : Registration arena (type_of% @original_cost_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@original_cost_threshold, zeroThreshold, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroThreshold zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def thresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@original_cost_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold.original_cost_threshold.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev comparisonSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def polynomial (u s : ℝ) : ℝ := (u ^ 2 - 10 * u + 4) * s - 2 * u - u ^ 2 * s ^ 2

private def smallerRoot (u : ℝ) : ℝ :=
  let a := u ^ 2 - 10 * u + 4
  4 * u / (a + Real.sqrt (a ^ 2 - 8 * u ^ 3))

private def comparisonActual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ => polynomial) (fun e => nomatch e)

private def comparisonZero : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def comparisonArena : Arena where
  signature := comparisonSignature
  Law R := ∀ {u s : ℝ}, u ∈ Icc (2 / 7) (1 / 3) → s ∈ Icc 0 1 →
    let p := R.readout () u
    (p s < 0 ↔ s < smallerRoot u) ∧ (p s = 0 ↔ s = smallerRoot u)

private theorem comparison_zero_rejected : ¬ comparisonArena.Law comparisonZero := by
  intro h
  have hu : (1 / 3 : ℝ) ∈ Icc (2 / 7) (1 / 3) := by norm_num
  have hs : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hneg : polynomial (1 / 3) 0 < 0 := by norm_num [polynomial]
  have hroot : 0 < smallerRoot (1 / 3) := (comparison_sign hu hs).1.mp hneg
  have hbad := (h hu hs).1.mpr hroot
  exact (lt_irrefl (0 : ℝ)) hbad

private theorem comparison_dependence : ObservationalDependence comparisonSignature comparisonActual := by
  intro _
  refine ⟨1 / 3, 0, 1, ?_⟩
  change polynomial (1 / 3) 0 ≠ polynomial (1 / 3) 1
  norm_num [polynomial]

def comparisonFamily : Registration comparisonArena (type_of% @comparison_sign) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation := ⟨@comparison_sign, comparisonZero, comparison_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity comparisonArena.Law
    comparisonActual comparisonZero comparison_zero_rejected
  dependence := comparison_dependence

set_option linter.style.longLine false in
def comparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comparison_sign) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold.comparison_sign.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature comparisonActual.readout comparisonActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingRatioThreshold
