import Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline
import D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness

/-! The sharp jump comparison observes the squared norm of the actual synthesis. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (target synthesis)
open _root_.D5.S3.Observer.Hilbert.NymanZeroTailJump (divisorJumpEnergy zero_tail_jump_energy)
open _root_.D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness (zero_tail_jump_energy_optimal)
open _root_.D5.S3.Observer.Hilbert.NymanTailCentering (tailMoment)
open Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline (signature actual)
open LeanInformationAudit

private def arena : Arena where
  signature := signature
  Law R := ∀ (C : ℝ), C < 4 →
    C ≤ 2 ∨ target ∈ _root_.D5.S3.Observer.Hilbert.NymanBeurlingConeResidual.M →
    ∃ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 ∧
      C * R.readout () N c < ∑' j, divisorJumpEnergy N c j

private def rejected : Realization signature :=
  realize signature (fun _ N c => ∑' j, divisorJumpEnergy N c j) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨N, c, _, hlt⟩ := h 1 (by norm_num) (Or.inl (by norm_num))
  change 1 * (∑' j, divisorJumpEnergy N c j) < ∑' j, divisorJumpEnergy N c j at hlt
  exact (lt_irrefl _ (by simpa only [one_mul] using hlt))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨N, c, hc, hlt⟩ := zero_tail_jump_energy_optimal 0 (by norm_num)
    (Or.inl (by norm_num))
  have hpos : 0 < ‖synthesis N c‖ ^ 2 := by
    have hle := (zero_tail_jump_energy N c hc).2
    simp only [zero_mul] at hlt
    linarith
  refine ⟨N, 0, c, ?_⟩
  change ‖synthesis N (0 : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≠ ‖synthesis N c‖ ^ 2
  simpa using hpos.ne

def family : Registration arena (type_of% @zero_tail_jump_energy_optimal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_tail_jump_energy_optimal, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_tail_jump_energy_optimal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness.zero_tail_jump_energy_optimal.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanZeroTailJumpSharpness
