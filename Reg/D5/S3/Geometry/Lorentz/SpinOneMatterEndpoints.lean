import D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.MovingMatterThreshold (energy)
open D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints (endpoint_bounds)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => energy true p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def endpointLaw (R : Realization signature) : Prop :=
  (∀ p : ℝ, 1 ≤ p → p ≤ 2 → Real.sqrt 32 < R.readout () () p + energy false (8 - p)) ∧
    energy true 2 + energy false 7 < Real.sqrt (81 / 2)

private abbrev arena : Arena := ⟨signature, endpointLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have atOne := law.1 1 (by norm_num) (by norm_num)
  change Real.sqrt 32 < 0 + energy false (8 - 1) at atOne
  have lightBelow : energy false 7 < Real.sqrt 32 := by
    apply (Real.sqrt_lt_sqrt_iff_of_pos (show 0 < (32 : ℝ) by norm_num)).2
    change 5 / 2 + ((7 : ℝ) ^ 2 - 13 / 16) / 2 -
      Real.sqrt (((7 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36) / 4 < 32
    linarith only [Real.sqrt_nonneg (((7 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36)]
  rw [zero_add, show (8 : ℝ) - 1 = 7 by norm_num] at atOne
  exact lt_asymm atOne lightBelow

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ne_of_lt ?_⟩
  change Real.sqrt (5 / 2 + ((1 : ℝ) ^ 2 - 13 / 16) / 2 +
      Real.sqrt (((1 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36) / 4) <
    Real.sqrt (5 / 2 + ((2 : ℝ) ^ 2 - 13 / 16) / 2 +
      Real.sqrt (((2 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36) / 4)
  have gap_le : Real.sqrt (((1 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36) ≤
      Real.sqrt (((2 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36) :=
    Real.sqrt_le_sqrt (by norm_num)
  apply Real.sqrt_lt_sqrt
  · linarith only [Real.sqrt_nonneg (((1 : ℝ) ^ 2 - 13 / 16) ^ 2 + 36)]
  · linarith only [gap_le]

def source : Registration arena (type_of% endpoint_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨endpoint_bounds, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    endpoint_bounds (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints.endpoint_bounds.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => energy true p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.SpinOneMatterEndpoints
