import D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition

open _root_.D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition
open _root_.D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination (walshBasis)
open _root_.D5.S3.Observer.Conditioning (unreadState)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Matrix
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Operator := Matrix (Fin 8) (Fin 8) ℂ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Operator) (fun _ => Operator)

private def actual : Realization signature :=
  realize signature (fun _ _ X => walshChannel X) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r :=
    (∀ X : Operator, r.readout () () X = ((8 : ℂ)⁻¹ * X.trace) • 1) ∧
    choi (r.readout () ()) = (8 : ℂ)⁻¹ • 1 ∧
    (choi (r.readout () ())).rank = 64 ∧
    (∀ i j k l : Fin 8, ((branch walshBasis i j)ᴴ * branch walshBasis k l).trace =
      if (i,j) = (k,l) then (8 : ℂ)⁻¹ else 0) ∧
    ∀ i j : Fin 8, branch walshBasis i j ≠ 0

private def prepared : Operator := Matrix.single 0 0 1

private theorem prepared_trace : prepared.trace = 1 := Matrix.trace_single_eq_same 0 1

private theorem nonzero_inverse_identity : (0 : Operator) ≠ (8 : ℂ)⁻¹ • 1 := by
  intro h
  have e := congrFun (congrFun h 0) 0
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  norm_num at e

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro h
  have observed := h.1 prepared
  change (0 : Operator) = ((8 : ℂ)⁻¹ * prepared.trace) • 1 at observed
  exact nonzero_inverse_identity (by simpa [prepared_trace] using observed)

private theorem zero_input : walshChannel 0 = 0 := by
  unfold walshChannel
  simp only [unreadState, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]

private theorem depends : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 0, prepared, ?_⟩
  change walshChannel 0 ≠ walshChannel prepared
  intro same
  have expected : walshChannel prepared = ((8 : ℂ)⁻¹ • 1 : Operator) :=
    by simpa [prepared_trace] using walsh_eight_channel_and_choi.1 prepared
  exact nonzero_inverse_identity (zero_input.symm.trans (same.trans expected))

def source : Registration arena (type_of% walsh_eight_channel_and_choi) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨walsh_eight_channel_and_choi, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    walsh_eight_channel_and_choi (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition.walsh_eight_channel_and_choi.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => walshChannel X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn","arg","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Dephasing.UnreadProjectiveComposition
