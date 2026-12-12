import D5.S3.Analysis.CentralSecondDifference
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Registrations of the tent integrals as observations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval

namespace Reg.D5.S3.Analysis.CentralSecondDifference

open _root_.D5.S3.Analysis.CentralSecondDifference
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace General

private abbrev Input := (ℝ → ℝ) × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => ∫ t in s.2.1 - s.2.2..s.2.1 + s.2.2,
    (s.2.2 - |t - s.2.1|) * s.1 t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (f f' f'' : ℝ → ℝ) (x h : ℝ), 0 ≤ h →
    (∀ t ∈ Icc (x - h) (x + h), HasDerivAt f (f' t) t) →
    (∀ t ∈ Icc (x - h) (x + h), HasDerivAt f' (f'' t) t) →
    ContinuousOn f'' (Icc (x - h) (x + h)) →
    f (x - h) - 2 * f x + f (x + h) = R.readout () () (f'', x, h)

private theorem quadratic_deriv (t : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
  convert (hasDerivAt_id t).pow 2 using 1
  · funext y
    rfl
  · norm_num [id]

private theorem linear_deriv (t : ℝ) : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
  simpa using (hasDerivAt_id t).const_mul (2 : ℝ)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (fun y => y ^ 2) (fun y => 2 * y) (fun _ => 2) 0 1 zero_le_one
    (fun t _ => quadratic_deriv t) (fun t _ => linear_deriv t) continuous_const.continuousOn
  norm_num [erased, realize] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (fun _ => 2, 0, 1), (fun _ => 0, 0, 1), ?_⟩
  have checked := eq_integral_tent (fun y => y ^ 2) (fun y => 2 * y) (fun _ => 2) 0 1
    zero_le_one (fun t _ => quadratic_deriv t) (fun t _ => linear_deriv t)
    continuous_const.continuousOn
  simp only [actual, realize, mul_zero, intervalIntegral.integral_zero]
  rw [← checked]
  norm_num

def source : Registration arena (type_of% @eq_integral_tent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_integral_tent, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_integral_tent) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.CentralSecondDifference.eq_integral_tent.__information_unit
  realizationName := `Reg.D5.S3.Analysis.CentralSecondDifference.General.source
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

end General

namespace InversePower

private abbrev Input := ℕ × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => ∫ t in s.2.1 - s.2.2..s.2.1 + s.2.2,
    (s.2.2 - |t - s.2.1|) * t ^ (-(s.1 : ℤ) - 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x h : ℝ), 0 ≤ h → h < x →
    (x - h) ^ (-(n : ℤ)) - 2 * x ^ (-(n : ℤ)) + (x + h) ^ (-(n : ℤ)) =
      (n : ℝ) * (n + 1) * R.readout () () (n, x, h)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law 1 2 1 zero_le_one (by norm_num)
  norm_num [erased, realize, zpow_neg] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (1, 2, 1), (1, 2, 0), ?_⟩
  intro heq
  simp only [actual, realize, sub_zero, add_zero, intervalIntegral.integral_same] at heq
  have checked := inverse_pow 1 2 1 zero_le_one (by norm_num)
  rw [heq] at checked
  norm_num [zpow_neg] at checked

def source : Registration arena (type_of% @inverse_pow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_pow, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_pow) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.CentralSecondDifference.inverse_pow.__information_unit
  realizationName := `Reg.D5.S3.Analysis.CentralSecondDifference.InversePower.source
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

end InversePower

end

end Reg.D5.S3.Analysis.CentralSecondDifference
