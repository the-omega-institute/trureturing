import D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Typed partial-transpose readout for real product-flat matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
  (partialTranspose_ofReal_flat_gram)
open _root_.Reg.Support

noncomputable section
universe u v

set_option linter.checkUnivs false in
private abbrev Spaces := Σ _ : Type u, Type v
private abbrev Input (p : Spaces.{u, v}) := Matrix (p.1 × p.2) (p.1 × p.2) ℝ
private abbrev Output (p : Spaces.{u, v}) := Matrix (p.1 × p.2) (p.1 × p.2) ℂ

set_option linter.checkUnivs false in
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Spaces.{u, v} Input Output

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ _ C => partialTranspose (C.map Complex.ofReal)) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u, v}
  Law model := ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (C : Input ⟨m, n⟩),
    Cᵀ = C →
    (∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    model.readout () ⟨m, n⟩ C =
      (2 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) - C.map Complex.ofReal

private abbrev small : Spaces.{u, v} := ⟨ULift.{u} Unit, ULift.{v} Unit⟩
private def cell : ULift.{u} Unit × ULift.{v} Unit := (ULift.up (), ULift.up ())

private theorem identity_flat (x : ULift.{u} Unit → ℝ) (y : ULift.{v} Unit → ℝ) :
    productVector x y ⬝ᵥ ((1 : Input small.{u, v}) *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [Matrix.one_mulVec]
  simp [dotProduct, productVector, Fintype.sum_prod_type]
  ring

private theorem rejects_zero : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := @law (ULift.{u} Unit) (ULift.{v} Unit) _ _ _ _
    (1 : Input small.{u, v}) Matrix.transpose_one identity_flat.{u, v}
  change (0 : Output small.{u, v}) =
    (2 : ℂ) • (1 : Output small.{u, v}) - (1 : Input small.{u, v}).map Complex.ofReal at h
  have hcell := congrFun (congrFun h cell.{u, v}) cell.{u, v}
  norm_num [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at hcell

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  rintro ⟨⟩
  refine ⟨small.{u, v}, 1, 0, ?_⟩
  intro h
  change partialTranspose ((1 : Input small.{u, v}).map Complex.ofReal) =
    partialTranspose ((0 : Input small.{u, v}).map Complex.ofReal) at h
  have hcell := congrFun (congrFun h cell.{u, v}) cell.{u, v}
  norm_num [partialTranspose, Matrix.map_apply] at hcell

def source : Registration arena.{u, v} (type_of% @partialTranspose_ofReal_flat_gram.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partialTranspose_ofReal_flat_gram.{u, v}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@partialTranspose_ofReal_flat_gram.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ C => partialTranspose (C.map Complex.ofReal)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end
end Reg.D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
