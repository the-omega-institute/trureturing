import Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline
import D5.S3.Observer.Hilbert.NymanZeroTailJump
import Mathlib.Tactic.FinCases

/-! The squared half-line synthesis norm is the readout for the balanced jump bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Observer.Hilbert.NymanZeroTailJump

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanZeroTailJump
open _root_.D5.S3.Observer.Hilbert.NymanTailCentering (tailMoment)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (synthesis)
open Reg.D5.S3.Observer.Hilbert.NymanPowerHalfline (signature actual rejected)
open LeanInformationAudit

private def arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 →
    Summable (divisorJumpEnergy N c) ∧
      (∑' j, divisorJumpEnergy N c j) ≤ 4 * R.readout () N c

private def balancedVector : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -2]

private theorem balancedVector_tail : tailMoment 2 balancedVector = 0 := by
  norm_num [tailMoment, balancedVector, Fin.sum_univ_two]

private theorem balancedVector_first : divisorJumpEnergy 2 balancedVector 0 = 1 := by
  norm_num [divisorJumpEnergy, balancedVector, Fin.sum_univ_two]

private theorem balancedVector_positive :
    0 < ∑' j, divisorJumpEnergy 2 balancedVector j := by
  have hs := (zero_tail_jump_energy 2 balancedVector balancedVector_tail).1
  have h := hs.le_tsum 0 (fun j _ => by unfold divisorJumpEnergy; positivity)
  rw [balancedVector_first] at h
  linarith

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hle := (h 2 balancedVector balancedVector_tail).2
  change (∑' j, divisorJumpEnergy 2 balancedVector j) ≤ (4 : ℝ) * 0 at hle
  linarith [balancedVector_positive]

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 0, balancedVector, ?_⟩
  change ‖synthesis 2 (0 : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≠
    ‖synthesis 2 balancedVector‖ ^ 2
  have hle := (zero_tail_jump_energy 2 balancedVector balancedVector_tail).2
  have hpos : 0 < ‖synthesis 2 balancedVector‖ ^ 2 := by
    linarith [balancedVector_positive]
  simpa using (ne_of_lt hpos)

def family : Registration arena (type_of% @zero_tail_jump_energy) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_tail_jump_energy, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_tail_jump_energy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanZeroTailJump.zero_tail_jump_energy.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanZeroTailJump.family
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
    owner := `D5.S3.Observer.Hilbert.NymanZeroTailJump
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def gramArena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)), tailMoment N c = 0 →
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      4 * (harmonic N : ℝ) ^ 2 * R.readout () N c

private theorem rejected_gram_law : ¬ gramArena.Law rejected := by
  intro h
  have hle := h 2 balancedVector balancedVector_tail
  change (∑ i : Fin 2, ‖balancedVector i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
    4 * (harmonic 2 : ℝ) ^ 2 * 0 at hle
  norm_num [balancedVector, Fin.sum_univ_two, norm_div] at hle

def gramFamily : Registration gramArena (type_of% @zero_tail_weighted_gram_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_tail_weighted_gram_lower, rejected, rejected_gram_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    gramArena.Law actual rejected rejected_gram_law
  dependence := observed_difference

def gramAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_tail_weighted_gram_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanZeroTailJump.zero_tail_weighted_gram_lower.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanZeroTailJump.gramFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gramArena⟩
  objectArena := .source ⟨gramArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gramArena ⟨gramFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => ‖synthesis N c‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanZeroTailJump
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanZeroTailJump
