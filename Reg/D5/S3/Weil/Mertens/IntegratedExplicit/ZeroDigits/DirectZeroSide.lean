import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open Set Filter MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Hyman40234
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open scoped Topology ENNReal

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => inclusiveAnalyticZeroDigitCount p.1 p.2) (fun e => nomatch e)

def zeroCount : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 →
    Tendsto (fun k : ℕ => (k : ℝ) *
      (count (d, k) / (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9))
      atTop (𝓝 (Hyman.centeredLogCoefficient d / Real.log 10))

private theorem zero_rejected : ¬ arena.Law zeroCount := by
  intro h
  have ht := h (d := 1) (by decide) (by decide)
  have he : ∀ k : ℕ, (k : ℝ) *
      (zeroCount.readout () () (1, k) /
        (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9) = (k : ℝ) * (- (1 / 9)) := by
    intro k
    simp [zeroCount, realize]
  simp_rw [he] at ht
  have hbot : Tendsto (fun k : ℕ => (k : ℝ) * (- (1 / 9))) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by norm_num)
  exact (not_tendsto_atBot_of_tendsto_nhds ht) hbot

private theorem count_at_one : inclusiveAnalyticZeroDigitCount 1 0 = 0 := by
  have ha : positiveOrdinateMeasure ({1} : Set ℝ) = 0 := by
    rw [positiveOrdinateMeasure_apply (measurableSet_singleton 1)]
    calc
      _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro n
        apply ite_eq_right
        rintro ⟨hγ, _⟩
        have h := actual_height_gt_ten (actualZero n)
          (actualData.zero_isNontrivial (actualOccurrenceEquiv n).1)
        change 10 < |ordinate n| at h
        rw [mem_singleton_iff.mp hγ] at h
        norm_num at h
      _ = 0 := tsum_zero
  simp [inclusiveAnalyticZeroDigitCount, positiveAnalyticOrdinateMeasure_eq, Measure.real, ha]

private theorem count_depends : ∃ k : ℕ,
    inclusiveAnalyticZeroDigitCount 1 0 ≠ inclusiveAnalyticZeroDigitCount 1 k := by
  by_contra! h
  have ht := actual_zero_decimal_limit_from_integrated_explicit_formula (d := 1) (by decide) (by decide)
  change Tendsto (fun k : ℕ => (k : ℝ) *
    (inclusiveAnalyticZeroDigitCount 1 k / (Zeta23.Ncount 0 ((10 : ℝ)^k) : ℝ) - 1 / 9)) atTop _ at ht
  have hz (k : ℕ) : inclusiveAnalyticZeroDigitCount 1 k = 0 := (h k).symm.trans count_at_one
  simp_rw [hz, zero_div, zero_sub] at ht
  have hbot : Tendsto (fun k : ℕ => (k : ℝ) * (- (1 / 9))) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by norm_num)
  exact (not_tendsto_atBot_of_tendsto_nhds ht) hbot

def evidence : Registration arena (type_of% @actual_zero_decimal_limit_from_integrated_explicit_formula) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_zero_decimal_limit_from_integrated_explicit_formula, zeroCount, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroCount zero_rejected
  dependence := by
    intro role
    cases role
    change ∃ (_ : Unit) (x y : ℕ × ℕ), inclusiveAnalyticZeroDigitCount x.1 x.2 ≠ inclusiveAnalyticZeroDigitCount y.1 y.2
    obtain ⟨k, hk⟩ := count_depends
    exact ⟨(), (1, 0), (1, k), hk⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_zero_decimal_limit_from_integrated_explicit_formula) (Realization signature) Unit Unit where
  unitName :=
    `Hyman40234.actual_zero_decimal_limit_from_integrated_explicit_formula.__information_unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inclusiveAnalyticZeroDigitCount p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def countMeasureArena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    ∀ {d : ℕ}, 1 ≤ d → d ≤ 9 → ∀ k : ℕ,
      count (d, k) =
        positiveAnalyticOrdinateMeasure.real (Hyman.digitSet d ∩ Icc 1 ((10 : ℝ)^k))

private theorem zero_count_measure_rejected : ¬ countMeasureArena.Law zeroCount := by
  intro h
  obtain ⟨k, hk⟩ := count_depends
  have hz := h (d := 1) (by decide) (by decide) k
  change 0 = _ at hz
  exact hk (count_at_one.trans
    (hz.trans (inclusiveAnalyticZeroDigitCount_eq_measure (d := 1) (by decide) (by decide) k).symm))

def countMeasureEvidence : Registration countMeasureArena
    (type_of% @inclusiveAnalyticZeroDigitCount_eq_measure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨inclusiveAnalyticZeroDigitCount_eq_measure, zeroCount, zero_count_measure_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    countMeasureArena.Law actual zeroCount zero_count_measure_rejected
  dependence := by
    intro role
    cases role
    change ∃ (_ : Unit) (x y : ℕ × ℕ),
      inclusiveAnalyticZeroDigitCount x.1 x.2 ≠ inclusiveAnalyticZeroDigitCount y.1 y.2
    obtain ⟨k, hk⟩ := count_depends
    exact ⟨(), (1, 0), (1, k), hk⟩

def countMeasureRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inclusiveAnalyticZeroDigitCount_eq_measure) (Realization signature) Unit Unit where
  unitName :=
    `Hyman40234.inclusiveAnalyticZeroDigitCount_eq_measure.__information_unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide.countMeasureEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨countMeasureArena⟩
  objectArena := .source ⟨countMeasureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countMeasureArena ⟨countMeasureEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inclusiveAnalyticZeroDigitCount p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits.DirectZeroSide
