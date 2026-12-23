import D5.S3.Analytic.Asymptotics.MeasurementShellAveraging
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the Gaussian density ratio along the selected plane. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MeasurementShellAveraging
open LeanInformationAudit MeasureTheory Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.MeasurementShellAveraging

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => Real.exp (-200 * L ^ 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private def rayLaw (R : Realization signature) : Prop :=
  ∀ L : ℝ,
    let E := R.readout () () L
    let pre := ∫ s in Iio (-2/5 : ℝ), gaussian s
    let bulk := Real.exp (-18) * ((∫ s : ℝ, gaussian s) - (1 - E) / 2 * pre)
    let shell := -(18/5) * ((1 - E) * radialMass - E/2 * L ^ 2 * angularMass)
      - (1/40) * (1 - E) * Real.exp (-50)
    let K := 1 - E - 20000 * (E * L ^ 2)
    (bulk + shell ≤ Real.exp (-18) * Real.sqrt (Real.pi / 200)
      - (18/5) * K * radialMass - (1/40) * (1 - E) * Real.exp (-50)) ∧
    (32 ≤ 199 * L ^ 2 → bulk + shell ≤ -(2445896377 : ℝ) / 34359738368000)

private abbrev arena : Arena := ⟨signature, rayLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 1).2 (by norm_num)
  change Real.exp (-18) * ((∫ s : ℝ, gaussian s) -
    (1 - 2) / 2 * (∫ s in Iio (-2/5 : ℝ), gaussian s)) +
    (-(18/5) * ((1 - 2) * radialMass - 2/2 * (1 : ℝ)^2 * angularMass) -
    (1/40) * (1 - 2) * Real.exp (-50)) ≤ -(2445896377 : ℝ) / 34359738368000 at h
  have hg (s : ℝ) : 0 ≤ gaussian s := (Real.exp_pos _).le
  have hfull : 0 ≤ ∫ s : ℝ, gaussian s := integral_nonneg hg
  have hpre : 0 ≤ ∫ s in Iio (-2/5 : ℝ), gaussian s := integral_nonneg hg
  have hradial : 0 ≤ radialMass := by
    unfold radialMass
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun r => mul_nonneg (sq_nonneg _) (hg r))
  have hangular : 0 ≤ angularMass := by
    unfold angularMass
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro r hr
    exact mul_nonneg (mul_nonneg (by linarith only [hr.2]) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hg r))
  have hbulk : 0 ≤ Real.exp (-18) * ((∫ s : ℝ, gaussian s) -
      (1 - 2) / 2 * (∫ s in Iio (-2/5 : ℝ), gaussian s)) :=
    mul_nonneg (Real.exp_pos _).le (by linarith only [hfull, hpre])
  nlinarith only [h, hbulk, hradial, hangular, (Real.exp_pos (-50 : ℝ)).le]

def source : Registration arena (type_of% @gaussian_measurement_shell_negative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gaussian_measurement_shell_negative, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change Real.exp (-200 * (0 : ℝ) ^ 2) ≠ Real.exp (-200 * (1 : ℝ) ^ 2)
    intro h
    have hlt := Real.exp_lt_exp.mpr (show (-200 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at hlt
    norm_num at h
    linarith only [h, hlt]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gaussian_measurement_shell_negative) (Realization signature) Unit Unit where
  unitName := `MeasurementShellAveraging.gaussian_measurement_shell_negative.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.MeasurementShellAveraging.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => Real.exp (-200 * c ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.MeasurementShellAveraging
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.MeasurementShellAveraging
