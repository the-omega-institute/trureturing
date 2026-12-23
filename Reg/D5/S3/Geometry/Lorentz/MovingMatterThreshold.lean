import D5.S3.Geometry.Lorentz.MovingMatterThreshold
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Calculus.Deriv.Shift
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.MovingMatterThreshold
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.MovingMatterThreshold

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => radialCurvature false q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => -1 - |radialCurvature true 0|) (fun e => nomatch e)

private def thresholdLaw (R : Realization signature) : Prop :=
  0 < radialCurvature false 0 ∧ radialCurvature false (Real.sqrt (85 / 16)) < 0 ∧
    ∀ p q : ℝ, 0 ≤ p → deriv (energy true) p = deriv (energy false) q →
      0 < radialCurvature true p + R.readout () () q

private abbrev arena : Arena := ⟨signature, thresholdLaw⟩

private theorem energy_derivative_at_zero (heavy : Bool) : deriv (energy heavy) 0 = 0 := by
  have even : (fun r => energy heavy (-r)) = energy heavy := by
    funext r
    change Real.sqrt (5 / 2 + ((-r) ^ 2 - 13 / 16) / 2 +
        (if heavy then Real.sqrt (((-r) ^ 2 - 13 / 16) ^ 2 + 36) / 4
          else -(Real.sqrt (((-r) ^ 2 - 13 / 16) ^ 2 + 36) / 4))) =
      Real.sqrt (5 / 2 + (r ^ 2 - 13 / 16) / 2 +
        (if heavy then Real.sqrt ((r ^ 2 - 13 / 16) ^ 2 + 36) / 4
          else -(Real.sqrt ((r ^ 2 - 13 / 16) ^ 2 + 36) / 4)))
    simp only [neg_sq]
  have h := deriv_comp_neg (energy heavy) (x := 0)
  rw [even, neg_zero] at h
  linarith only [h]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have stationary : deriv (energy true) 0 = deriv (energy false) 0 := by
    rw [energy_derivative_at_zero, energy_derivative_at_zero]
  have positive := h.2.2 0 0 le_rfl stationary
  change 0 < radialCurvature true 0 + (-1 - |radialCurvature true 0|) at positive
  linarith only [positive, le_abs_self (radialCurvature true 0)]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, Real.sqrt (85 / 16), ?_⟩
  change radialCurvature false 0 ≠ radialCurvature false (Real.sqrt (85 / 16))
  exact ne_of_gt (stationary_split_nondegenerate.2.1.trans stationary_split_nondegenerate.1)

def source : Registration arena (type_of% @stationary_split_nondegenerate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨stationary_split_nondegenerate, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stationary_split_nondegenerate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.MovingMatterThreshold.stationary_split_nondegenerate.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.MovingMatterThreshold.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => radialCurvature false q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.MovingMatterThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.MovingMatterThreshold
