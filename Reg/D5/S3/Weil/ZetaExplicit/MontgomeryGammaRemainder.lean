import D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The uniform remainder law uses the norm comparison at a fixed proposed constant. -/

set_option autoImplicit false

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ C _ => C + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x →
    R.readout () C (centeredGammaResidual x t) ≤ C

private theorem bridge : (type_of% centered_gamma_integral_bound) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨C, _, h⟩
  have bad := h 1 0 le_rfl
  change C + 1 ≤ C at bad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% centered_gamma_integral_bound) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp centered_gamma_integral_bound, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    centered_gamma_integral_bound (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder.centered_gamma_integral_bound.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
