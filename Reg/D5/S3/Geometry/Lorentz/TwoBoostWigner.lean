import D5.S3.Geometry.Lorentz.TwoBoostWigner
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.TwoBoostWigner

open _root_.D5.S3.Geometry.Lorentz.TwoBoostWigner
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Real

noncomputable section

private abbrev endpointSignature := signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def rejected : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev sumArena : Arena where
  signature := endpointSignature
  Law O := ∀ a b : ℝ, center a b + amplitude a b = O.readout () a b

private def sumActual : Realization endpointSignature :=
  realize endpointSignature (fun _ a b => cosh ((a + b) / 2)) (fun e => nomatch e)

private theorem sum_rejected : ¬ sumArena.Law rejected := by
  intro h
  have he := (center_add_amplitude 0 0).symm.trans (h 0 0)
  change cosh ((0 + 0) / 2) = 0 at he
  norm_num at he

def sumSource : Registration sumArena (type_of% @center_add_amplitude) where
  actual := sumActual
  bridge := Iff.rfl
  variation := ⟨@center_add_amplitude, rejected, sum_rejected⟩
  sensitivity := sensitivity sumArena.Law sumActual rejected sum_rejected
  dependence := by
    intro i
    refine ⟨0, 0, 2, ?_⟩
    change cosh ((0 + 0) / 2) ≠ cosh ((0 + (2)) / 2)
    norm_num [ne_of_lt (one_lt_cosh.mpr one_ne_zero)]

def sumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@center_add_amplitude) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostWigner.center_add_amplitude.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostWigner.sumSource
  realizationSource := none
  generated := false
  arena := .source ⟨sumArena⟩
  objectArena := .source ⟨sumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sumArena ⟨sumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ a b => cosh ((a + b) / 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostWigner
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev differenceArena : Arena where
  signature := endpointSignature
  Law O := ∀ a b : ℝ, center a b - amplitude a b = O.readout () a b

private def differenceActual : Realization endpointSignature :=
  realize endpointSignature (fun _ a b => cosh ((a - b) / 2)) (fun e => nomatch e)

private theorem difference_rejected : ¬ differenceArena.Law rejected := by
  intro h
  have he := (center_sub_amplitude 0 0).symm.trans (h 0 0)
  change cosh ((0 - 0) / 2) = 0 at he
  norm_num at he

def differenceSource : Registration differenceArena (type_of% @center_sub_amplitude) where
  actual := differenceActual
  bridge := Iff.rfl
  variation := ⟨@center_sub_amplitude, rejected, difference_rejected⟩
  sensitivity := sensitivity differenceArena.Law differenceActual rejected difference_rejected
  dependence := by
    intro i
    refine ⟨0, 0, -2, ?_⟩
    change cosh ((0 - 0) / 2) ≠ cosh ((0 - (-2)) / 2)
    norm_num [ne_of_lt (one_lt_cosh.mpr one_ne_zero)]

def differenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@center_sub_amplitude) (Realization endpointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TwoBoostWigner.center_sub_amplitude.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TwoBoostWigner.differenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨differenceArena⟩
  objectArena := .source ⟨differenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source differenceArena ⟨differenceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ a b => cosh ((a - b) / 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TwoBoostWigner
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.TwoBoostWigner
