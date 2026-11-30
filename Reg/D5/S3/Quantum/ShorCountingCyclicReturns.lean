import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.ShorCountingCyclicReturns
import Reg.D5.S3.Quantum.ShorCountingMarginal

namespace Reg.D5.S3.Quantum.ShorCountingCyclicReturns

open QuantumShorOrderFindingCore QuantumPhaseEstimationGeneral
open _root_.D5.S3.Quantum.ShorCountingCyclicReturns
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.D5.S3.Quantum.ShorCountingMarginal.ActualCountingReadout
open scoped BigOperators

noncomputable section

private def sample : Parameters := ⟨2, by norm_num, 1, by norm_num, 1, by norm_num⟩

private theorem sample_period : sample.period = 1 := by
  change orderOf ((1 : Nat) : ZMod sample.modulus) = 1
  rw [Nat.cast_one, orderOf_one]

private def zeroBiasArena : Arena where
  signature := signature
  Law R := ∀ (c : Parameters) (n : ℕ), let Q := 2 ^ n; let r := c.period; let b := Q % r
    (r : ℝ) * (Q : ℝ)^2 * R.readout () c (runQPE c.modularOperator n c.input 0) =
      (Q : ℝ)^2 + (b : ℝ) * ((r : ℝ) - b)

private def zeroDivisibilityArena : Arena where
  signature := signature
  Law R := ∀ (c : Parameters) (n : ℕ),
    R.readout () c (runQPE c.modularOperator n c.input 0) = (c.period : ℝ)⁻¹ ↔
      c.period ∣ 2^n

private def fourierArena : Arena where
  signature := signature
  Law R := ∀ (c : Parameters) (n : ℕ) (t : Fin (2^n)),
    (∑ y, kernel (2^n) y t * (R.readout () c (runQPE c.modularOperator n c.input y) : ℂ)) =
      ((2^n : ℕ):ℂ)⁻¹ *
        ((((2^n-t.val):ℕ):ℂ)*(if c.period ∣ t.val then 1 else 0) +
          (t.val:ℂ)*(if c.period ∣ (2^n-t.val) then 1 else 0))

private theorem zeroBiasRejected : ¬ zeroBiasArena.Law rejected := by
  intro h
  have ho := h sample 0
  norm_num [rejected, realize, sample_period] at ho

private theorem zeroDivisibilityRejected : ¬ zeroDivisibilityArena.Law rejected := by
  intro h
  have ho := h sample 0
  norm_num [rejected, realize, sample_period] at ho

private theorem fourierRejected : ¬ fourierArena.Law rejected := by
  intro h
  have ho := h sample 0 0
  norm_num [rejected, realize, sample_period] at ho

def zeroBiasSource : Registration zeroBiasArena (type_of% @counting_zero_bias) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counting_zero_bias, rejected, zeroBiasRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity zeroBiasArena.Law actual rejected zeroBiasRejected
  dependence := mixtureSource.dependence

def zeroDivisibilitySource : Registration zeroDivisibilityArena
    (type_of% @counting_zero_eq_inverse_order_iff_dvd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counting_zero_eq_inverse_order_iff_dvd, rejected, zeroDivisibilityRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    zeroDivisibilityArena.Law actual rejected zeroDivisibilityRejected
  dependence := mixtureSource.dependence

def fourierSource : Registration fourierArena (type_of% @counting_marginal_fourier_coefficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@counting_marginal_fourier_coefficient, rejected, fourierRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity fourierArena.Law actual rejected fourierRejected
  dependence := mixtureSource.dependence

def zeroBiasRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@counting_zero_bias) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Quantum.ShorCountingCyclicReturns.counting_zero_bias.__information_unit
  realizationName := `Reg.D5.S3.Quantum.ShorCountingCyclicReturns.zeroBiasSource
  realizationSource := none
  generated := false
  arena := .source ⟨zeroBiasArena⟩
  objectArena := .source ⟨zeroBiasArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroBiasArena ⟨zeroBiasSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => normSquared v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ShorCountingCyclicReturns
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def zeroDivisibilityRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@counting_zero_eq_inverse_order_iff_dvd) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Quantum.ShorCountingCyclicReturns.counting_zero_eq_inverse_order_iff_dvd.__information_unit
  realizationName := `Reg.D5.S3.Quantum.ShorCountingCyclicReturns.zeroDivisibilitySource
  realizationSource := none
  generated := false
  arena := .source ⟨zeroDivisibilityArena⟩
  objectArena := .source ⟨zeroDivisibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroDivisibilityArena ⟨zeroDivisibilitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => normSquared v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ShorCountingCyclicReturns
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def fourierRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@counting_marginal_fourier_coefficient) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Quantum.ShorCountingCyclicReturns.counting_marginal_fourier_coefficient.__information_unit
  realizationName := `Reg.D5.S3.Quantum.ShorCountingCyclicReturns.fourierSource
  realizationSource := none
  generated := false
  arena := .source ⟨fourierArena⟩
  objectArena := .source ⟨fourierArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fourierArena ⟨fourierSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => normSquared v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ShorCountingCyclicReturns
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.ShorCountingCyclicReturns
