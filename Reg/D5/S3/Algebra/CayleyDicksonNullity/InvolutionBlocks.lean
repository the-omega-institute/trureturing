import D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registration for the dimension formula of systems coupled along an involution. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks

open _root_.D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

namespace HalfCount

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ V : Type w, Σ _ : AddCommGroup V, Module F V)
    (fun p => letI := p.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2; Submodule p.1 p.2.2.1)
        (fun _ => ℕ)

private def actual : Realization sig.{u, w} :=
  realize sig (fun _ p K =>
    letI := p.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2; Module.finrank p.1 K) (fun e => nomatch e)

private def rejected : Realization sig.{u, w} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, w}
  Law r := ∀ {F : Type u} [field : Field F] {ι : Type v} {V : Type w} [Fintype ι]
    [group : AddCommGroup V] [module : Module F V]
    (φ : V ≃ₗ[F] (ι → F)) (τ : ι → ι) (_ : ∀ k, τ (τ k) = k) (_ : ∀ k, τ k ≠ k)
    (A B : ι → F) (K : Submodule F V)
    [DecidablePred fun k => A k * A (τ k) = B k * B (τ k)]
    [DecidablePred fun k => A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0]
    (_ : ∀ x, x ∈ K ↔ ∀ k, A k * φ x k + B k * φ x (τ k) = 0),
    2 * r.readout () ⟨F, field, V, group, module⟩ K =
      (Finset.univ.filter fun k => A k * A (τ k) = B k * B (τ k)).card +
        (Finset.univ.filter fun k => A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0).card

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  let φ : PUnit.{w + 1} ≃ₗ[Q.{u}] (PEmpty.{v + 1} → Q.{u}) :=
    { toFun := fun _ => 0
      invFun := fun _ => PUnit.unit
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _ }
  have h0 := h φ id (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    ⊤ (fun x => ⟨fun _ k => k.elim, fun _ => trivial⟩)
  change (2 * 1 : ℕ) = _ at h0
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.filter_empty, Finset.card_empty] at h0
  omega

private theorem dependence : ObservationalDependence sig.{u, w} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, ULift.{w} ℚ, inferInstance,
    inferInstanceAs (Module (ULift.{u} ℚ) (ULift.{w} ℚ))⟩, ⊥, ⊤, ?_⟩
  change Module.finrank Q.{u} (⊥ : Submodule Q.{u} (ULift.{w} ℚ)) ≠
    Module.finrank Q.{u} (⊤ : Submodule Q.{u} (ULift.{w} ℚ))
  rw [finrank_bot, finrank_top]
  intro h
  have h1 : Module.finrank Q.{u} (ULift.{w} ℚ) = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' (ULift.up 1 : ULift.{w} ℚ) (by
      intro h; exact one_ne_zero (congrArg ULift.down h))]
    exact fun x => ⟨ULift.up x.down, ULift.ext (mul_one x.down)⟩
  omega

def source : Registration arena.{u, v, w} (type_of% @two_mul_finrank_eq_card.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_mul_finrank_eq_card.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_mul_finrank_eq_card.{u, v, w}) (Realization sig.{u, w}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks.two_mul_finrank_eq_card.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks.HalfCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p K =>
    letI := p.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2; Module.finrank p.1 K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfCount

end Reg.D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
