import D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Kronecker

namespace Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
  (maximal_flat_purity_same_special_orthogonal_orbit)
open _root_.Reg.Support

noncomputable section

private abbrev Joint := Fin 5 × Fin 5
private abbrev State := Matrix Joint Joint ℝ
private abbrev Rotation := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Params := Σ _ : Rotation, Rotation

private abbrev signature : Signature :=
  SingleDependentReadout.signature Params (fun _ => State) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ p C => (p.1 ⊗ₖ p.2)ᵀ * C * (p.1 ⊗ₖ p.2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (B C : State)
    (_hB : B.PosSemidef) (_hC : C.PosSemidef)
    (_hflatB : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (_hflatC : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (_hmaxB : (B ^ 2).trace = (89 : ℝ) / 625)
    (_hmaxC : (C ^ 2).trace = (89 : ℝ) / 625),
    ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      B = model.readout () ⟨P, Q⟩ C

private theorem maximal_nonzero (B : State)
    (hmax : (B ^ 2).trace = (89 : ℝ) / 625) : B ≠ 0 := by
  intro h
  rw [h] at hmax
  norm_num at hmax

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  obtain ⟨B, hB, _, hflat, hmax⟩ := sharp_normalized_flat_five_by_five_purity.1
  obtain ⟨_, _, _, _, _, _, hzero⟩ := law B B hB hB hflat hflat hmax hmax
  exact maximal_nonzero B hmax hzero

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  obtain ⟨B, _, _, _, hmax⟩ := sharp_normalized_flat_five_by_five_purity.1
  refine ⟨⟨1, 1⟩, B, 0, ?_⟩
  change ((1 : Rotation) ⊗ₖ (1 : Rotation))ᵀ * B * (1 ⊗ₖ 1) ≠
    ((1 : Rotation) ⊗ₖ (1 : Rotation))ᵀ * (0 : State) * (1 ⊗ₖ 1)
  simpa only [Matrix.one_kronecker_one, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one] using maximal_nonzero B hmax

def source : Registration arena (type_of% @maximal_flat_purity_same_special_orthogonal_orbit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨maximal_flat_purity_same_special_orthogonal_orbit, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@maximal_flat_purity_same_special_orthogonal_orbit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p C => (p.1 ⊗ₖ p.2)ᵀ * C * (p.1 ⊗ₖ p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
    definition := none
    coordinates := #[8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
