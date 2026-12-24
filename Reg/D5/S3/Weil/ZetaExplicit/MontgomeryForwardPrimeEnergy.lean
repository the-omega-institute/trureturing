import D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy

open LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def testBound : ℝ :=
  288 * Real.pi * (Real.log 4 + 4) * (2 + 1) * Real.log (2 * 1)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => testBound + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {x T : ℝ}, 1 ≤ x → 2 ≤ T →
    (∫ t in (0 : ℝ)..T, (R.readout () () (∑' n : ℕ, positivePrimeTerm x t n)) ^ 2) ≤
      288 * Real.pi * (Real.log 4 + 4) * (T+x) * Real.log (2*x)

private theorem bridge : (type_of% (@positive_prime_mean_square)) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have bad := h (x := 1) (T := 2) le_rfl le_rfl
  change (∫ _ : ℝ in (0 : ℝ)..2, (testBound + 1)^2) ≤ testBound at bad
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bad
  have hBound : 0 ≤ testBound := by unfold testBound; positivity
  nlinarith [sq_nonneg testBound]

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  simp [actual, realize]

def family : Registration arena (type_of% (@positive_prime_mean_square)) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@positive_prime_mean_square), rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positive_prime_mean_square) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy.positive_prime_mean_square.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy.family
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
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "arg",
        "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryForwardPrimeEnergy
