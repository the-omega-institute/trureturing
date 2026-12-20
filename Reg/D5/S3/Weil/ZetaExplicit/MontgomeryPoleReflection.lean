import D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The two estimates observe the norms of the pole pair and reflected series. -/

set_option autoImplicit false

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection

open LeanInformationAudit Complex Zeta23
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejectedAbove (bound : ℝ) : Realization signature :=
  realize signature (fun _ _ _ => bound + 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize]

private abbrev poleArena : Arena where
  signature := signature
  Law R := ∀ x t : ℝ, 1 ≤ x →
    R.readout () () (paperFT (montgomeryTest x t) (I / 2) +
      paperFT (montgomeryTest x t) (-I / 2)) ≤
      8 * (Real.sqrt x + 1 / Real.sqrt x) / (3 * (1 + t ^ 2)) ∧
    ‖paperFT (montgomeryTest x 0) (I / 2) + paperFT (montgomeryTest x 0) (-I / 2)‖ =
      8 * (Real.sqrt x + 1 / Real.sqrt x) / 3

private theorem poleBridge : (type_of% pole_pair_bound) ↔ poleArena.Law actual := Iff.rfl

private theorem poleRejectedFails : ¬ poleArena.Law (rejectedAbove (16 / 3)) := by
  intro h
  have bad := (h 1 0 le_rfl).1
  change (16 / 3 : ℝ) + 1 ≤
    8 * (Real.sqrt 1 + 1 / Real.sqrt 1) / (3 * (1 + (0 : ℝ) ^ 2)) at bad
  norm_num at bad

def poleFamily : Registration poleArena (type_of% pole_pair_bound) where
  actual := actual
  bridge := poleBridge
  variation := ⟨poleBridge.mp pole_pair_bound, rejectedAbove (16 / 3), poleRejectedFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    poleArena.Law actual (rejectedAbove (16 / 3)) poleRejectedFails
  dependence := dependence

private abbrev reflectedMass : ℝ := (-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re

private abbrev reflectedArena : Arena where
  signature := signature
  Law R := ∀ x t : ℝ, 1 ≤ x →
    R.readout () () (∑' n, negativePrimeTerm x t n) ≤ reflectedMass / x ∧
    ‖∑' n, negativePrimeTerm x 0 n‖ = reflectedMass / x

private theorem reflectedBridge :
    (type_of% reflected_prime_bound) ↔ reflectedArena.Law actual := Iff.rfl

private theorem reflectedRejectedFails : ¬ reflectedArena.Law (rejectedAbove reflectedMass) := by
  intro h
  have bad := (h 1 0 le_rfl).1
  change reflectedMass + 1 ≤ reflectedMass / 1 at bad
  rw [div_one] at bad
  linarith

def reflectedFamily : Registration reflectedArena (type_of% reflected_prime_bound) where
  actual := actual
  bridge := reflectedBridge
  variation := ⟨reflectedBridge.mp reflected_prime_bound,
    rejectedAbove reflectedMass, reflectedRejectedFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    reflectedArena.Law actual (rejectedAbove reflectedMass) reflectedRejectedFails
  dependence := dependence

def poleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    pole_pair_bound (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection.pole_pair_bound.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection.poleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨poleArena⟩
  objectArena := .source ⟨poleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source poleArena ⟨poleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def reflectedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    reflected_prime_bound (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection.reflected_prime_bound.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection.reflectedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reflectedArena⟩
  objectArena := .source ⟨reflectedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reflectedArena ⟨reflectedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
