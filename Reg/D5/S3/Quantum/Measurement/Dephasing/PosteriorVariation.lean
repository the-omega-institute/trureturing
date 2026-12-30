import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation
open _root_.D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation (IsPOVM)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators MatrixOrder ComplexOrder

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin n → Mat) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := IsPOVM optimizer ∧ variation optimizer = 841/1280 ∧
    ∀ (n : ℕ) (E : Fin n → Mat), IsPOVM E → R.readout () n E ≤ 841/1280

private def actual : Realization signature :=
  realize signature (fun _ _ E => variation E) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro H
  have h : IsPOVM (fun _ : Fin 1 => (1 : Mat)) := ⟨fun _ => Matrix.PosSemidef.one, by simp⟩
  have bad := H.2.2 1 _ h
  norm_num [rejected, realize] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let e : Fin (8*8) ≃ Index × Index := finProdFinEquiv.symm
  refine ⟨64, optimizer ∘ e, fun _ => 0, ?_⟩
  change variation (optimizer ∘ e) ≠ variation (fun _ : Fin 64 => (0 : Mat))
  have h : variation (optimizer ∘ e) = variation optimizer := by
    unfold variation
    rw [← e.sum_comp]
    rfl
  have hz : variation (fun _ : Fin 64 => (0 : Mat)) = 0 := by
    unfold variation
    change (∑ _m : Fin 64, ∑ i : Index,
      |((updated 0) i i).re - (updated 0).trace.re/8|)/16 = 0
    simp [updated]
  rw [h, result.2.1, hz]
  norm_num

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation.result.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ E => variation E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PosteriorVariation
