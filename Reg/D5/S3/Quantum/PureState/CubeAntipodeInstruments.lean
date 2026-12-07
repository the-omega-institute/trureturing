import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.PureState.CubeAntipodeInstruments

namespace Reg.D5.S3.Quantum.PureState.CubeAntipodeInstruments

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ComplexConjugate
open Matrix _root_.D5.S3.Quantum.PureState.CubeAntipodeInstruments
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

namespace FourReadout

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => Fin 2) (fun _ => Matrix (Fin 2) (Fin 5) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ => Four.success) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Four in
abbrev arena : Arena where
  signature := signature
  Law R := (∑ r, (R.readout () () r).conjTranspose * success r) +
      (∑ r, (failure r).conjTranspose * failure r) = 1 ∧
      ∀ (z : ℂ) (u : ℝ) (_ : 0 < u) (_ : conj z * z = (u : ℂ))
        (_ : z^4 = (u : ℂ)^2) (_ : 1 + u^2 = 4*u),
        PhyslibLeaf.MatrixMap.of_kraus success success (input z u) = (2/3 : ℂ) • target z u

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have entry := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℂ => X 1 1) h.1
  norm_num [rejected, realize, Four.failure, Four.success, Fin.sum_univ_succ,
    Matrix.sum_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] at entry

def family : Registration arena (type_of% (@Four.four_copy_instrument)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Four.four_copy_instrument, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have entry := congrArg (fun X : Matrix (Fin 2) (Fin 5) ℂ => X 0 0) h
    norm_num [actual, realize, Four.success] at entry

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Four.four_copy_instrument) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.CubeAntipodeInstruments.Four.four_copy_instrument.audit
  realizationName := `Reg.D5.S3.Quantum.PureState.CubeAntipodeInstruments.FourReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Four.success) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.CubeAntipodeInstruments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FourReadout

namespace FiveReadout

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => Matrix (Fin 6) (Fin 6) ℂ) (fun _ => Matrix (Fin 2) (Fin 2) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ => Five.action) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Five in
abbrev arena : Arena where
  signature := signature
  Law R := ∃ channel : QuantumChannel (Fin 6) (Fin 2),
      (∀ X : Matrix (Fin 6) (Fin 6) ℂ, CStarMatrix.ofMatrix.symm
        (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) = R.readout () () X) ∧
      ∀ (z : ℂ) (u : ℝ) (_ : 0 < u) (_ : conj z * z = (u : ℂ))
        (_ : z^4 = (u : ℂ)^2) (_ : 1 + u^2 = 4*u) (c : ℂ),
        let v := c • dicke z
        (CStarMatrix.ofMatrix.symm
          (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix (vecMulVec v (star v))))).mulVec
            ![1,z] = 0

private theorem action_trace (X : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix.trace (Five.action X) = Matrix.trace X := by
  obtain ⟨channel, action_eq, _⟩ := Five.five_copy_channel
  rw [← action_eq X]
  exact channel.trace_preserving (CStarMatrix.ofMatrix X)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨channel, zero_action, _⟩
  have trace_eq := channel.trace_preserving (CStarMatrix.ofMatrix (1 : Matrix (Fin 6) (Fin 6) ℂ))
  have zero_output := congrArg Matrix.trace (zero_action 1)
  change _ = Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ) at zero_output
  have impossible : Matrix.trace (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      Matrix.trace (0 : Matrix (Fin 2) (Fin 2) ℂ) := trace_eq.symm.trans zero_output
  norm_num at impossible

def family : Registration arena (type_of% (@Five.five_copy_channel)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Five.five_copy_channel, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    intro h
    have traces := congrArg Matrix.trace h
    change Matrix.trace (Five.action 0) = Matrix.trace (Five.action 1) at traces
    simp [action_trace] at traces

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Five.five_copy_channel) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.CubeAntipodeInstruments.Five.five_copy_channel.audit
  realizationName := `Reg.D5.S3.Quantum.PureState.CubeAntipodeInstruments.FiveReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Five.action) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.CubeAntipodeInstruments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiveReadout

end

end Reg.D5.S3.Quantum.PureState.CubeAntipodeInstruments
