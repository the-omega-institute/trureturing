import D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Typed raw purity readout for the real product-flat PPT bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity
  (raw_purity_le_of_real_product_flat_ppt)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
  (partialTranspose_ofReal_flat_gram)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.Reg.Support

noncomputable section
universe u v

private structure Spaces where
  left : Type u
  right : Type v
  leftFinite : Fintype left
  rightFinite : Fintype right
  leftEq : DecidableEq left
  rightEq : DecidableEq right

private abbrev Input (p : Spaces.{u, v}) := Matrix (p.left × p.right) (p.left × p.right) ℝ

set_option linter.checkUnivs false in
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Spaces.{u, v} Input (fun _ => ℝ)

private def purity (p : Spaces.{u, v}) (C : Input p) : ℝ :=
  letI := p.leftFinite
  letI := p.rightFinite
  letI := p.leftEq
  letI := p.rightEq
  (C ^ 2).trace

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p C => purity p C) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u, v}
  Law model := ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (C : Input ⟨m, n, inferInstance, inferInstance, inferInstance, inferInstance⟩),
    C.PosSemidef →
    (∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    (partialTranspose (C.map Complex.ofReal)).PosSemidef →
    model.readout () ⟨m, n, inferInstance, inferInstance, inferInstance, inferInstance⟩ C ≤
      (Fintype.card (m × n) : ℝ) + 2 * (↑(Fintype.card (m × n) / 2) : ℝ)

private abbrev small : Spaces.{u, v} :=
  ⟨ULift.{u} Unit, ULift.{v} Unit, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem identity_flat (x : ULift.{u} Unit → ℝ) (y : ULift.{v} Unit → ℝ) :
    productVector x y ⬝ᵥ ((1 : Input small.{u, v}) *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [Matrix.one_mulVec]
  simp [dotProduct, productVector, Fintype.sum_prod_type]
  ring

private theorem identity_ppt :
    (partialTranspose ((1 : Input small.{u, v}).map Complex.ofReal)).PosSemidef := by
  rw [partialTranspose_ofReal_flat_gram _ Matrix.transpose_one identity_flat.{u, v}]
  convert (Matrix.PosSemidef.one : (1 : Matrix
    (ULift.{u} Unit × ULift.{v} Unit) (ULift.{u} Unit × ULift.{v} Unit) ℂ).PosSemidef) using 1
  ext i j
  by_cases hij : i = j <;> norm_num [Matrix.one_apply, hij]

private theorem rejects_constant : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := @law (ULift.{u} Unit) (ULift.{v} Unit) _ _ _ _
    (1 : Input small.{u, v}) Matrix.PosSemidef.one identity_flat.{u, v} identity_ppt.{u, v}
  change (2 : ℝ) ≤ (Fintype.card (ULift.{u} Unit × ULift.{v} Unit) : ℝ) +
      2 * (↑(Fintype.card (ULift.{u} Unit × ULift.{v} Unit) / 2) : ℝ) at h
  norm_num [Fintype.card_prod] at h

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  rintro ⟨⟩
  refine ⟨small.{u, v}, 0, 1, ?_⟩
  change ((0 : Input small.{u, v}) ^ 2).trace ≠ ((1 : Input small.{u, v}) ^ 2).trace
  simp [Fintype.card_prod]

def source : Registration arena.{u, v} (type_of% @raw_purity_le_of_real_product_flat_ppt.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@raw_purity_le_of_real_product_flat_ppt.{u, v}, rejected, rejects_constant⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_constant
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@raw_purity_le_of_real_product_flat_ppt.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity.audit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p C => purity p C) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatPPTPurity
