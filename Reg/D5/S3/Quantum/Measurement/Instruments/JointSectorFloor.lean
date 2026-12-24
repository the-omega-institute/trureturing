import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.Instruments.JointSectorFloor
import Reg.Support.UniverseSingleReadout

/-! The largest supported floor depends on the ambient inverse-root norm. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.JointSectorFloor

open _root_.D5.S3.Quantum.Measurement.Instruments.JointSectorFloor
open _root_.D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open _root_.D5.S3.Quantum.Lieb.SupportPerspectiveTransport
open _root_.D5.S3.Quantum.Lieb.SupportPerspectiveTransformer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u

private abbrev Params := Σ n : Type u, Σ _ : Fintype n, Σ _ : DecidableEq n, Matrix n n ℂ
private abbrev Sig := signature Params.{u} (fun p => Matrix p.1 p.1 ℂ) (fun _ => ℝ)

private def actual : Realization Sig.{u} :=
  realize Sig (fun _ p P =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2.1
    let W := spectralInverseSqrt p.2.2.2
    ‖W * P * W‖) (fun e => nomatch e)

private def erased : Realization Sig.{u} :=
  realize Sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := Sig.{u}
  Law r := ∀ {n : Type u} [nf : Fintype n] [nd : DecidableEq n] (X P : Matrix n n ℂ),
    X.PosSemidef → P.PosSemidef → P ≠ 0 →
    spectralSupport X * P = P → P * spectralSupport X = P →
    IsGreatest {x : ℝ | 0 ≤ x ∧ x • P ≤ X} (r.readout () ⟨n, nf, nd, X⟩ P)⁻¹

private abbrev Index := ULift.{u} Unit
private abbrev Sample := Matrix Index.{u} Index.{u} ℂ

private theorem sample_support : spectralSupport (1 : Sample.{u}) = 1 := by
  obtain ⟨_, _, _, _, _, _, hs, _⟩ :=
    spectral_sqrt_normalization (1 : Sample.{u}) Matrix.PosSemidef.one
  simpa only [Matrix.mul_one] using hs

private theorem sample_inverse_root : spectralInverseSqrt (1 : Sample.{u}) = 1 := by
  obtain ⟨hRW, _, _, _⟩ :=
    spectral_sqrt_inverse_products (1 : Sample.{u}) Matrix.PosSemidef.one
  simpa only [CFC.sqrt_one, Matrix.one_mul, sample_support] using hRW

private theorem erasedFails : ¬ arena.{u}.Law erased := by
  intro h
  have maximizer := h (1 : Sample.{u}) 1 Matrix.PosSemidef.one Matrix.PosSemidef.one
    one_ne_zero (by simp [sample_support]) (by simp [sample_support])
  have feasible : (1 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x • (1 : Sample.{u}) ≤ 1} :=
    ⟨zero_le_one, by simp⟩
  have impossible := maximizer.2 feasible
  change (1 : ℝ) ≤ (0 : ℝ)⁻¹ at impossible
  norm_num at impossible

private theorem dependence : ObservationalDependence Sig.{u} actual := by
  intro role
  refine ⟨⟨Index.{u}, inferInstance, inferInstance, 1⟩, 1, (2 : ℝ) • (1 : Sample.{u}), ?_⟩
  simp [actual, realize, sample_inverse_root, norm_smul]

private def family : Registration arena.{u} (type_of% (@greatest_supported_floor.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@greatest_supported_floor.{u}, erased, erasedFails⟩
  sensitivity := sensitivity arena.Law actual erased erasedFails
  dependence := dependence

open LeanInformationAudit

private def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@greatest_supported_floor.{u}) (Realization Sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.JointSectorFloor.greatest_supported_floor.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Sig (fun _ p P =>
    letI : Fintype p.1 := p.2.1
    letI : DecidableEq p.1 := p.2.2.1
    ‖spectralInverseSqrt p.2.2.2 * P * spectralInverseSqrt p.2.2.2‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.JointSectorFloor
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end
end Reg.D5.S3.Quantum.Measurement.Instruments.JointSectorFloor
