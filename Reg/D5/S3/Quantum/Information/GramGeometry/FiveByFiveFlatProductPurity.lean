import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity)
open _root_.Reg.Support

noncomputable section

private abbrev Joint := Fin 5 × Fin 5
private abbrev State := Matrix Joint Joint ℝ
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Unit (fun _ => State) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ B => (B ^ 2).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    IsGreatest {q : ℝ | ∃ B : State, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
        (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) ∧
      model.readout () () B = q} ((89 : ℝ) / 625)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨B, _, _, _, hq⟩ := h.1
  change (0 : ℝ) = 89 / 625 at hq
  norm_num at hq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨B, _, _, _, hq⟩ := sharp_normalized_flat_five_by_five_purity.1
  refine ⟨(), 0, B, ?_⟩
  change (((0 : State) ^ 2).trace) ≠ (B ^ 2).trace
  rw [hq]
  norm_num

def source : Registration arena (type_of% @sharp_normalized_flat_five_by_five_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_normalized_flat_five_by_five_purity, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_normalized_flat_five_by_five_purity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.sharp_normalized_flat_five_by_five_purity.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => (B ^ 2).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
