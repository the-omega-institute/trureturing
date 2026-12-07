import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.PureState.CubeAntipodeOptimality

namespace Reg.D5.S3.Quantum.PureState.CubeAntipodeOptimality

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Quantum.PureState.CubeAntipodeOptimality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature := SingleDependentReadout.signature Nat (fun _ => ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ n z => (spinorProjector (tensorSpinor n z)).trace)
    (fun e => nomatch e)

private def zeroTrace : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : Nat) (z : ℂ) (u : ℝ), CubePromise z u →
    r.readout () n z = (1 + (u : ℂ)) ^ n

private theorem witness : ∃ z u, CubePromise z u := by
  let u : ℝ := 2 - Real.sqrt 3
  have square : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have root : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have pos : 0 < u := by dsimp [u]; nlinarith
  let r := Real.sqrt u
  have r2 : (r : ℂ) ^ 2 = (u : ℂ) := by
    exact_mod_cast (show r ^ 2 = u from Real.sq_sqrt pos.le)
  refine ⟨(r : ℂ), u, pos, ?_, ?_, ?_⟩
  · simpa [Complex.conj_ofReal, pow_two] using r2
  · rw [show (r : ℂ) ^ 4 = ((r : ℂ) ^ 2) ^ 2 by ring, r2]
  · dsimp [u]
    nlinarith

private theorem rejects_zero : ¬ arena.Law zeroTrace := by
  intro law
  obtain ⟨z, u, promise⟩ := witness
  have zeroCopies := law 0 z u promise
  change (0 : ℂ) = (1 + (u : ℂ)) ^ 0 at zeroCopies
  norm_num at zeroCopies

private theorem zero_spinor_trace : (spinorProjector (tensorSpinor 1 0)).trace = 1 := by
  unfold Matrix.trace
  rw [Finset.sum_eq_single (∅ : BitWords 1)]
  · simp [Matrix.diag, spinorProjector, Matrix.vecMulVec, tensorSpinor]
  · intro word _hne not_empty
    have card_ne_zero : word.card ≠ 0 := by simpa using not_empty
    simp [Matrix.diag, spinorProjector, Matrix.vecMulVec, tensorSpinor, zero_pow card_ne_zero]
  · simp

def family : Registration arena (type_of% (@tensor_spinor_trace)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tensor_spinor_trace, zeroTrace, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual zeroTrace rejects_zero
  dependence := by
    rintro ⟨⟩
    obtain ⟨z, u, promise⟩ := witness
    refine ⟨1, 0, z, ?_⟩
    intro same
    change (spinorProjector (tensorSpinor 1 0)).trace =
      (spinorProjector (tensorSpinor 1 z)).trace at same
    rw [zero_spinor_trace, tensor_spinor_trace 1 z u promise, pow_one] at same
    have realPart := congrArg Complex.re same
    simp at realPart
    exact (ne_of_gt promise.1) realPart

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tensor_spinor_trace) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.CubeAntipodeOptimality.tensor_spinor_trace.audit
  realizationName := `Reg.D5.S3.Quantum.PureState.CubeAntipodeOptimality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n z => (spinorProjector (tensorSpinor n z)).trace)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.CubeAntipodeOptimality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.PureState.CubeAntipodeOptimality
