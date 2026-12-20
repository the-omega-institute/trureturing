import D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The uniform remainder law uses the norm comparison at a fixed proposed constant. -/

set_option autoImplicit false

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder

open LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
open _root_.Zeta23 (paperFT)

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℂ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ C z => decide (‖z‖ ≤ C)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x →
    R.readout () C ((1 / (2 * Real.pi) : ℂ) *
      (∫ r : ℝ, paperFT (montgomeryTest x t) r * (Zeta23.EF.gammaBracket r : ℂ)) -
        ((Zeta23.EF.gammaBracket t / x : ℝ) : ℂ)) = true

private theorem bridge : (type_of% centered_gamma_integral_bound) ↔ arena.Law actual := by
  simp only [arena, actual, realize, decide_eq_true_eq]

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨C, _, h⟩
  have bad := h 1 0 le_rfl
  change false = true at bad
  cases bad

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
  readout := some (realize signature (fun _ C z => decide (‖z‖ ≤ C)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
