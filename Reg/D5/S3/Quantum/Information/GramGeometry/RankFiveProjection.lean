import D5.S3.Quantum.Information.GramGeometry.RankFiveProjection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.RankFiveProjection (sharp_normalized_flat_five_by_five_projection)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RankFiveProjection

noncomputable section

private abbrev Gram := Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Gram (fun _ => Gram) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ B P => (P * B).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    IsGreatest {q : ℝ | ∃ B P : Gram,
      (B.PosSemidef ∧ B.trace = 1 ∧
        (∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
          (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))) ∧
      P.IsHermitian ∧ P * P = P ∧ P.rank = 5 ∧ model.readout () B P = q} ((19 : ℝ) / 25)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, hvalue⟩ := law.1
  change (0 : ℝ) = 19 / 25 at hvalue
  norm_num at hvalue

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨B, P, _, _, _, _, hvalue⟩ := sharp_normalized_flat_five_by_five_projection.1
  refine ⟨B, 0, P, ?_⟩
  change ((0 : Gram) * B).trace ≠ (P * B).trace
  rw [zero_mul, trace_zero, hvalue]
  norm_num

def source : Registration arena (type_of% @sharp_normalized_flat_five_by_five_projection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_normalized_flat_five_by_five_projection, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_normalized_flat_five_by_five_projection) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RankFiveProjection.sharp_normalized_flat_five_by_five_projection.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RankFiveProjection.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ B P => (P * B).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RankFiveProjection
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RankFiveProjection
