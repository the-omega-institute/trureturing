import D5.S3.Analysis.PeriodicRiccatiBarrier
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Reg.Support.UniverseSingleReadout

/-! Source-bound registration for the periodic Riccati comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace Reg.D5.S3.Analysis.PeriodicRiccatiBarrier

open _root_.D5.S3.Analysis.PeriodicRiccatiBarrier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p x => p.profile x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ p : Problem,
      let observe := R.readout () p
      0 < p.period →
      0 < p.gap →
      (p.orientation = 1 ∨ p.orientation = -1) →
      (∀ a b, AbsolutelyContinuousOnInterval p.profile a b) →
      Function.Periodic p.profile p.period →
      (∀ᵐ x, 0 < p.coefficient x ∧ p.coefficient x ≤ p.ymax) →
      (∀ᵐ x, 0 < p.scale x ∧ p.scale x ≤ p.Smax) →
      (∀ᵐ x, p.gap ≤ (2 * p.coefficient x - p.profile x) * p.profile x -
        2 * p.scale x * p.orientation * deriv p.profile x) →
      p.gap ≤ p.ymax^2 ∧
      0 < p.ymax - Real.sqrt (p.ymax^2 - p.gap) ∧
      ∀ x, p.ymax - Real.sqrt (p.ymax^2 - p.gap) ≤ observe x ∧
        observe x ≤ p.ymax + Real.sqrt (p.ymax^2 - p.gap) ∧
        observe x ^ 2 - 2 * p.ymax * observe x + p.gap ≤ 0

private abbrev sample : Problem where
  period := 2 * Real.pi
  Smax := 1
  ymax := 2
  gap := 1
  orientation := 1
  scale := fun _ => 1
  coefficient := fun _ => 2
  profile := fun x => 2 + Real.sin x

private theorem sample_ac (a b : ℝ) : AbsolutelyContinuousOnInterval sample.profile a b := by
  change AbsolutelyContinuousOnInterval (fun x => 2 + Real.sin x) a b
  exact (contDiff_const.add Real.contDiff_sin).contDiffOn.absolutelyContinuousOnInterval

private theorem sample_period : Function.Periodic sample.profile sample.period := by
  intro x
  change 2 + Real.sin (x + 2 * Real.pi) = 2 + Real.sin x
  rw [Real.sin_periodic x]

private theorem sample_row :
    ∀ᵐ x, sample.gap ≤ (2 * sample.coefficient x - sample.profile x) * sample.profile x -
      2 * sample.scale x * sample.orientation * deriv sample.profile x := by
  filter_upwards with x
  change (1 : ℝ) ≤ (2 * 2 - (2 + Real.sin x)) * (2 + Real.sin x) -
    2 * 1 * 1 * deriv (fun x => 2 + Real.sin x) x
  rw [((Real.hasDerivAt_sin x).const_add 2).deriv]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.cos_le_one x, sq_nonneg (Real.cos x)]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hb := h sample (by dsimp [sample]; positivity) (by norm_num [sample])
    (Or.inl rfl) sample_ac sample_period (Filter.Eventually.of_forall (by norm_num [sample]))
    (Filter.Eventually.of_forall (by norm_num [sample])) sample_row
  have hbad := (hb.2.2 0).2.2
  change (0 : ℝ)^2 - 2 * 2 * 0 + 1 ≤ 0 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 0, Real.pi/2, ?_⟩
  change (2 + Real.sin 0 : ℝ) ≠ 2 + Real.sin (Real.pi / 2)
  rw [Real.sin_zero, Real.sin_pi_div_two]
  norm_num

def source : Registration arena (type_of% @positive_range) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positive_range, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_range) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.PeriodicRiccatiBarrier.positive_range.__information_unit
  realizationName := `Reg.D5.S3.Analysis.PeriodicRiccatiBarrier.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.profile x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.PeriodicRiccatiBarrier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analysis.PeriodicRiccatiBarrier
