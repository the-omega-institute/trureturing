import D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare

open Finset MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.DirichletPolynomialMeanSquare
open _root_.D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (a : ℕ → ℂ) {T : ℝ}, 2 ≤ T →
    (∫ t in (0 : ℝ)..T, ‖polynomial N a t‖ ^ 2) ≤
      32 * Real.pi * ∑ n ∈ Icc 1 N, (T + n) * (R.readout () () (a n)) ^ 2

private theorem bridge : (type_of% length_weighted_mean_square) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have bad := h 1 (fun _ => (1 : ℂ)) (T := 2) le_rfl
  have hp (t : ℝ) : ‖polynomial 1 (fun _ => (1 : ℂ)) t‖ = 1 := by
    simp [polynomial, norm_phase]
  simp_rw [hp] at bad
  norm_num [rejected, realize, intervalIntegral.integral_const] at bad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  simp [actual, realize]

def family : Registration arena (type_of% length_weighted_mean_square) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp length_weighted_mean_square, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    length_weighted_mean_square (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare.length_weighted_mean_square "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare.family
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
    owner := `D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Asymptotics.DirichletLengthMeanSquare
